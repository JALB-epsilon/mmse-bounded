import Two.Growth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The transform of a density with respect to a measure on a bounded interval, and its
derivatives along curves. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

/-- The transform of a density. -/
def tr (μ : Measure ℝ) (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x ∂μ

/-- The density times a power. -/
def pw (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := x ^ j * f x

/-- An integrable density on `[-K, K]`. -/
structure Dens (μ : Measure ℝ) (f : ℝ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  int : Integrable f μ
  out : ∀ᵐ x ∂μ, K < |x| → f x = 0

variable {μ : Measure ℝ} {f : ℝ → ℝ} {K : ℝ}

theorem Dens.pw (h : Dens μ f K) (j : ℕ) : Dens μ (pw j f) K := by
  refine ⟨h.nonneg, ?_, h.out.mono fun x hx h1 ↦ by rw [Two.pw, hx h1, mul_zero]⟩
  refine Integrable.mono' (h.int.abs.const_mul (K ^ j))
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ j).aestronglyMeasurable.mul h.int.aestronglyMeasurable) ?_
  filter_upwards [h.out] with x hx
  rw [Two.pw, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h1 : K < |x|
  · simp [hx h1]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp h1) j) (abs_nonneg _)

theorem Dens.bound (h : Dens μ f K) {M T : ℝ} {z : ℂ} (hT : |T| ≤ M) (hz : ‖z‖ ≤ M) :
    ∀ᵐ x ∂μ, ‖Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x‖ ≤
      exp (M * (K ^ 2 / 2) + M * K) * |f x| := by
  have hM : 0 ≤ M := (abs_nonneg T).trans hT
  filter_upwards [h.out] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h1 : K < |x|
  · simp [hx h1]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [norm_kernel]
  refine exp_le_exp.mpr (add_le_add ?_ ?_)
  · have h2 : x ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp h1) 2
    calc T * (x ^ 2 / 2) ≤ |T| * (x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self T) (by positivity)
      _ ≤ M * (K ^ 2 / 2) := by gcongr
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm z).trans hz) (not_lt.mp h1) (abs_nonneg _) hM

theorem Dens.meas (h : Dens μ f K) (T : ℝ) (z : ℂ) : AEStronglyMeasurable
    (fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x) μ :=
  (Continuous.aestronglyMeasurable (by fun_prop)).mul h.int.ofReal.aestronglyMeasurable

theorem Dens.integrable (h : Dens μ f K) (T : ℝ) (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x) μ :=
  Integrable.mono' (h.int.abs.const_mul _) (h.meas T z)
    (h.bound (le_max_left |T| ‖z‖) (le_max_right |T| ‖z‖))

/-- The transform is jointly continuous. -/
theorem Dens.continuous (h : Dens μ f K) : Continuous (Function.uncurry (tr μ f)) := by
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  have hb : ∀ᶠ r : ℝ × ℂ in 𝓝 q, |r.1| ≤ ‖q‖ + 1 ∧ ‖r.2‖ ≤ ‖q‖ + 1 := by
    filter_upwards [(continuous_norm.tendsto q).eventually (gt_mem_nhds (lt_add_one ‖q‖))] with r hr
    exact ⟨(norm_fst_le r).trans hr.le, (norm_snd_le r).trans hr.le⟩
  refine continuousAt_of_dominated (F := fun (r : ℝ × ℂ) (x : ℝ) ↦
    Complex.exp ((r.1 * (x ^ 2 / 2) : ℝ) + r.2 * x) * f x)
    (Eventually.of_forall fun r ↦ h.meas r.1 r.2) (hb.mono fun r hr ↦ h.bound hr.1 hr.2)
    (h.int.abs.const_mul _) (Eventually.of_forall fun x ↦ ?_)
  exact Continuous.continuousAt (by fun_prop)

/-- **Derivative of the transform along a curve.** -/
theorem Dens.hasDerivAt (h : Dens μ f K) {τ τ' : ℝ → ℝ} {γ γ' : ℝ → ℂ} {s₀ s : ℝ} (hs : s₀ < s)
    (hτ : ∀ t, s₀ < t → HasDerivAt τ (τ' t) t) (hγ : ∀ t, s₀ < t → HasDerivAt γ (γ' t) t)
    (hτ' : ContinuousOn τ' (Ioi s₀)) (hγ' : ContinuousOn γ' (Ioi s₀)) :
    HasDerivAt (fun t ↦ tr μ f (τ t) (γ t))
      (τ' s * (tr μ (Two.pw 2 f) (τ s) (γ s) / 2) + γ' s * tr μ (Two.pw 1 f) (τ s) (γ s)) s := by
  set δ := (s - s₀) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsub : ∀ t ∈ Metric.closedBall s δ, s₀ < t := fun t ht ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have := (abs_le.mp ht).1
    rw [hδ] at this
    linarith
  have hcτ : ContinuousOn τ (Metric.closedBall s δ) := fun t ht ↦
    (hτ t (hsub t ht)).continuousAt.continuousWithinAt
  have hcγ : ContinuousOn γ (Metric.closedBall s δ) := fun t ht ↦
    (hγ t (hsub t ht)).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall s δ).exists_bound_of_continuousOn hcτ
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall s δ).exists_bound_of_continuousOn hcγ
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall s δ).exists_bound_of_continuousOn (hτ'.mono hsub)
  obtain ⟨M₄, hM₄⟩ := (isCompact_closedBall s δ).exists_bound_of_continuousOn (hγ'.mono hsub)
  set M := max M₁ M₂ with hM
  let g' : ℝ → ℝ → ℂ := fun t x ↦ τ' t * ((Complex.exp ((τ t * (x ^ 2 / 2) : ℝ) + γ t * x) *
    Two.pw 2 f x) / 2) + γ' t * (Complex.exp ((τ t * (x ^ 2 / 2) : ℝ) + γ t * x) * Two.pw 1 f x)
  have hg' (t : ℝ) : Integrable (g' t) μ :=
    ((((h.pw 2).integrable (τ t) (γ t)).div_const 2).const_mul _).add
      (((h.pw 1).integrable (τ t) (γ t)).const_mul _)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ Complex.exp ((τ t * (x ^ 2 / 2) : ℝ) + γ t * x) * f x) (F' := g')
    (bound := fun x ↦ M₃ * (exp (M * (K ^ 2 / 2) + M * K) * |Two.pw 2 f x| / 2) +
      M₄ * (exp (M * (K ^ 2 / 2) + M * K) * |Two.pw 1 f x|)) (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall fun t ↦ h.meas (τ t) (γ t)) (h.integrable (τ s) (γ s))
    (hg' s).aestronglyMeasurable ?_ ?_ ?_).2
  · refine key.congr_deriv ?_
    simp only [g']
    rw [integral_add ((((h.pw 2).integrable (τ s) (γ s)).div_const 2).const_mul _)
      (((h.pw 1).integrable (τ s) (γ s)).const_mul _)]
    congr 1
    · exact (integral_const_mul _ _).trans (congrArg _ (integral_div _ _))
    · exact integral_const_mul _ _
  · have hall : ∀ j, ∀ᵐ x ∂μ, K < |x| → Two.pw j f x = 0 := fun j ↦ (h.pw j).out
    filter_upwards [h.out] with x hx t ht
    have ht' := Metric.ball_subset_closedBall ht
    have b3 : |τ' t| ≤ M₃ := hM₃ t ht'
    have b4 := hM₄ t ht'
    have hb (j : ℕ) : ‖Complex.exp ((τ t * (x ^ 2 / 2) : ℝ) + γ t * x) * Two.pw j f x‖ ≤
        exp (M * (K ^ 2 / 2) + M * K) * |Two.pw j f x| := by
      have hτM : |τ t| ≤ M := (hM₁ t ht').trans (le_max_left _ _)
      have hγM : ‖γ t‖ ≤ M := (hM₂ t ht').trans (le_max_right _ _)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hτM
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases h1 : K < |x|
      · simp [Two.pw, hx h1]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [norm_kernel]
      refine exp_le_exp.mpr (add_le_add ?_ ?_)
      · have h2 : x ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp h1) 2
        calc τ t * (x ^ 2 / 2) ≤ |τ t| * (x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ M * (K ^ 2 / 2) := by gcongr
      · refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul ((Complex.abs_re_le_norm _).trans hγM) (not_lt.mp h1) (abs_nonneg _) hM0
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul b3 (div_le_div_of_nonneg_right (hb 2) (by norm_num)) (by positivity)
        ((abs_nonneg _).trans b3)
    · rw [norm_mul]
      exact mul_le_mul b4 (hb 1) (norm_nonneg _) ((norm_nonneg _).trans b4)
  · exact ((((h.pw 2).int.abs.const_mul _).div_const 2).const_mul _).add
      (((h.pw 1).int.abs.const_mul _).const_mul _)
  · refine Eventually.of_forall fun x t ht ↦ ?_
    have ht' := hsub t (Metric.ball_subset_closedBall ht)
    have h1 : HasDerivAt (fun t ↦ ((τ t * (x ^ 2 / 2) : ℝ) : ℂ) + γ t * x)
        (((τ' t * (x ^ 2 / 2) : ℝ) : ℂ) + γ' t * x) t :=
      (((hτ t ht').mul_const (x ^ 2 / 2)).ofReal_comp).add ((hγ t ht').mul_const (x : ℂ))
    refine (h1.cexp.mul_const (f x : ℂ)).congr_deriv ?_
    simp only [g', Two.pw]
    push_cast
    ring

end MMSE.Two
