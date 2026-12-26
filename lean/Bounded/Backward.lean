import Bounded.ExpInt
import Mathlib.Probability.Distributions.Gaussian.Real

/-! A half at time zero as a Gaussian average of its values at a later time, on a vertical
line. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ProbabilityTheory

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ}

theorem gaussian_tail {v : NNReal} {r : ℝ} (hv : (v : ℝ) ≤ r) :
    (gaussianReal 0 v).real {y | r < |y|} ≤ 2 * exp (-(r / 2)) := by
  have hmgf (t : ℝ) (ht : t ^ 2 = 1) : mgf id (gaussianReal 0 v) t ≤ exp (r / 2) := by
    rw [mgf_id_gaussianReal]
    exact exp_le_exp.mpr (by rw [ht]; linarith)
  have hint (t : ℝ) : Integrable (fun y ↦ exp (t * id y)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal t
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := 1) r zero_le_one
    (hint 1)
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := -1) (-r)
    (by norm_num) (hint (-1))
  have e : exp (-r) * exp (r / 2) = exp (-(r / 2)) := by rw [← exp_add]; congr 1; ring
  have h3 : (gaussianReal 0 v).real {y | r ≤ id y} ≤ exp (-(r / 2)) := by
    refine h1.trans ?_
    rw [neg_one_mul, ← e]
    exact mul_le_mul_of_nonneg_left (hmgf 1 (by norm_num)) (exp_pos _).le
  have h4 : (gaussianReal 0 v).real {y | id y ≤ -r} ≤ exp (-(r / 2)) := by
    refine h2.trans ?_
    rw [neg_neg, one_mul, ← e]
    exact mul_le_mul_of_nonneg_left (hmgf (-1) (by norm_num)) (exp_pos _).le
  calc _ ≤ (gaussianReal 0 v).real ({y | r ≤ id y} ∪ {y | id y ≤ -r}) := by
        refine measureReal_mono fun y hy ↦ ?_
        rcases lt_abs.mp (show r < |y| from hy) with h | h
        · exact Or.inl h.le
        · exact Or.inr (by simp only [mem_setOf_eq, id]; linarith)
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

theorem norm_exp_mul_I (a b : ℝ) : ‖Complex.exp ((a : ℂ) * b * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

theorem factor_average (hK : ∀ᵐ x ∂μ, |x| ≤ K) (k m : ℝ) {s : ℝ} (hs : 0 ≤ s) (u : ℂ) :
    cfactor μ 1 k m 0 u = ∫ y : ℝ, cfactor μ 1 k m s ⟨u.re - k * s, u.im + y⟩
      ∂(gaussianReal 0 ⟨s, hs⟩) := by
  set v : NNReal := ⟨s, hs⟩ with hv
  have hvs : ((v : ℝ) : ℂ) = s := rfl
  let F : ℝ → ℝ → ℂ := fun y x ↦ Complex.exp (u * (x - m : ℝ) + (s * ((x - m) ^ 2 / 2) : ℝ)) *
    Complex.exp ((x - m : ℝ) * y * Complex.I)
  have hF (y : ℝ) : cfactor μ 1 k m s ⟨u.re - k * s, u.im + y⟩ = ∫ x, F y x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [one_mul, ← Complex.exp_add]
    congr 1
    have e : (⟨u.re - k * s, u.im + y⟩ : ℂ) = u - k * s + y * Complex.I := by
      apply Complex.ext <;> simp
    rw [e]
    push_cast
    ring
  simp only [hF]
  have hmeas : Continuous (Function.uncurry F) := by
    simp only [F, Function.uncurry_def]; fun_prop
  have hint : Integrable (Function.uncurry F) ((gaussianReal 0 v).prod μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (exp (|u.re| * (K + |m|) + s * ((K + |m|) ^ 2 / 2))) ?_
    have h1 : ∀ᵐ w ∂((gaussianReal 0 v).prod μ), |w.2| ≤ K :=
      Measure.quasiMeasurePreserving_snd.ae hK
    filter_upwards [h1] with w hw
    have h2 : |w.2 - m| ≤ K + |m| := (abs_sub _ _).trans (by linarith)
    simp only [F, Function.uncurry_def]
    rw [norm_mul, norm_exp_mul_I, mul_one, Complex.norm_exp]
    refine exp_le_exp.mpr ?_
    rw [Complex.add_re, Complex.re_mul_ofReal, Complex.ofReal_re]
    refine add_le_add ((le_abs_self _).trans ?_) ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) hs
      exact sq_le_sq' (by linarith [(abs_le.mp h2).1]) (abs_le.mp h2).2
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [F]
  rw [← const_mul_integral]
  have h3 := charFun_apply_real (μ := gaussianReal 0 v) (x - m)
  rw [charFun_gaussianReal] at h3
  rw [← h3, one_mul, ← Complex.exp_add]
  congr 1
  rw [hvs]
  push_cast
  ring

/-- A bound at time zero from values at a later time, near the same height. -/
theorem exists_backward (hK : ∀ᵐ x ∂μ, |x| ≤ K) (k m : ℝ) {s r M : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (u : ℂ) (hM : ∀ y : ℝ, ‖cfactor μ 1 k m s ⟨u.re - k * s, y⟩‖ ≤ M) :
    ∃ y : ℝ, |y - u.im| ≤ r ∧ ‖cfactor μ 1 k m 0 u‖ ≤
      ‖cfactor μ 1 k m s ⟨u.re - k * s, y⟩‖ + 2 * (M * exp (-(r / 2))) := by
  have hr : 0 ≤ r := hs.trans hsr
  let f : ℝ → ℂ := fun y ↦ cfactor μ 1 k m s ⟨u.re - k * s, u.im + y⟩
  have hf : Continuous f := by
    have h1 : Differentiable ℂ (cfactor μ 1 k m s) :=
      differentiableOn_univ.mp ((heat_cfactor hK 1 k m).joint.space s trivial)
    refine h1.continuous.comp ?_
    have e : (fun y : ℝ ↦ (⟨u.re - k * s, u.im + y⟩ : ℂ)) =
        fun y : ℝ ↦ (u - k * s + y * Complex.I : ℂ) := by
      funext y; apply Complex.ext <;> simp
    rw [e]; fun_prop
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_Icc (a := -r) (b := r)).exists_isMaxOn
    ⟨0, by linarith, hr⟩ hf.norm.continuousOn
  refine ⟨u.im + y₀, by rw [add_sub_cancel_left]; exact abs_le.mpr hy₀, ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set v : NNReal := ⟨s, hs⟩ with hv
  let A : Set ℝ := {y | r < |y|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hb (y : ℝ) : ‖f y‖ ≤ ‖f y₀‖ + A.indicator (fun _ ↦ M) y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      exact (hM _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · rw [indicator_of_notMem hy, add_zero]
      exact hmax (abs_le.mp (not_lt.mp hy))
  rw [factor_average hK k m hs u]
  have hi : Integrable (fun y ↦ ‖f y₀‖ + A.indicator (fun _ ↦ M) y) (gaussianReal 0 v) :=
    (integrable_const _).add ((integrable_const M).indicator hA)
  calc _ ≤ ∫ y, (‖f y₀‖ + A.indicator (fun _ ↦ M) y) ∂(gaussianReal 0 v) :=
        norm_integral_le_of_norm_le hi (Eventually.of_forall hb)
    _ = ‖f y₀‖ + (gaussianReal 0 v).real A * M := by
        rw [integral_add (integrable_const _) ((integrable_const M).indicator hA),
          integral_indicator_const _ hA]
        simp
    _ ≤ ‖f y₀‖ + 2 * exp (-(r / 2)) * M :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (gaussian_tail (v := v) hsr) hM0)
    _ = _ := by simp only [f]; ring

end MMSE.Bounded.Tilt
