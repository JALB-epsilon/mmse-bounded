import Two.Trans
import Match.Late
import Bounded.WholeLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! The difference of the tails of two laws, and the difference of their transforms and of their
critical values in terms of its transform. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt MMSE.Symm

/-- The difference of the tails. -/
def tails (P R : Measure ℝ) (x : ℝ) : ℝ := P.real (Ici x) - R.real (Ici x)

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}

theorem tail_measurable (P : Measure ℝ) [IsProbabilityMeasure P] :
    Measurable fun x ↦ P.real (Ici x) :=
  Antitone.measurable fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)

omit [IsProbabilityMeasure P] in
theorem tail_right (hP : ∀ᵐ x ∂P, |x| ≤ K) {x : ℝ} (hx : K < x) : P.real (Ici x) = 0 := by
  have h1 : P (Ici x) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hP)
    have h2 : x ≤ y := hy
    exact not_le.mpr ((hx.trans_le h2).trans_le (le_abs_self y))
  rw [measureReal_def, h1, ENNReal.toReal_zero]

theorem tail_left (hP : ∀ᵐ x ∂P, |x| ≤ K) {x : ℝ} (hx : x ≤ -K) : P.real (Ici x) = 1 := by
  have h1 : P (Ici x) = 1 := by
    rw [prob_compl_eq_zero_iff measurableSet_Ici |>.symm]
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hP)
    have h2 : y < x := not_le.mp hy
    exact not_le.mpr (by linarith [neg_abs_le y])
  rw [measureReal_def, h1, ENNReal.toReal_one]

theorem tails_dens (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) :
    Dens volume (tails P R) K := by
  have hout (x : ℝ) (hx : K < |x|) : tails P R x = 0 := by
    rcases lt_abs.mp hx with h | h
    · rw [tails, tail_right hP h, tail_right hR h, sub_zero]
    · rw [tails, tail_left hP (by linarith), tail_left hR (by linarith), sub_self]
  have hm : Measurable (tails P R) := (tail_measurable P).sub (tail_measurable R)
  refine ⟨hK, ?_, Eventually.of_forall hout⟩
  have h1 : IntegrableOn (tails P R) (Icc (-K) K) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    have h1 : 0 ≤ P.real (Ici x) := measureReal_nonneg
    have h2 : 0 ≤ R.real (Ici x) := measureReal_nonneg
    have h3 : P.real (Ici x) ≤ 1 := measureReal_le_one
    have h4 : R.real (Ici x) ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs, abs_le, tails]
    constructor <;> linarith
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp h1
  by_contra h2
  exact hx (hout x (by
    by_contra h3
    exact h2 (abs_le.mp (not_lt.mp h3))))

/-- Integration by parts against one law. -/
theorem parts_one (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) {φ φ' : ℝ → ℂ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ') :
    ∫ x, φ x ∂P = φ (-K) + ∫ s in Ioc (-K) K, φ' s * P.real (Ici s) := by
  set ν := (volume : Measure ℝ).restrict (Ioc (-K) K) with hν
  let F : ℝ → ℝ → ℂ := fun x s ↦ (Iic x).indicator φ' s
  have hF (x s : ℝ) : F x s = {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ φ' q.2) (x, s) := by
    by_cases h : s ≤ x <;> simp [F, h]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hK⟩)
  have hFi : Integrable (Function.uncurry F) (P.prod ν) := by
    have hm : Measurable (Function.uncurry F) := by
      have : Function.uncurry F = {q : ℝ × ℝ | q.2 ≤ q.1}.indicator fun q ↦ φ' q.2 :=
        funext fun q ↦ hF q.1 q.2
      rw [this]
      exact (hc.measurable.comp measurable_snd).indicator
        (measurableSet_le measurable_snd measurable_fst)
    refine Integrable.of_bound hm.aestronglyMeasurable M ?_
    have h1 : ∀ᵐ q ∂(P.prod ν), q.2 ∈ Ioc (-K) K :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with q hq
    change ‖(Iic q.1).indicator φ' q.2‖ ≤ M
    refine (norm_indicator_le_norm_self _ _).trans (hM _ (Ioc_subset_Icc_self hq))
  have e1 : ∀ᵐ x ∂P, φ x = φ (-K) + ∫ s, F x s ∂ν := by
    filter_upwards [hP] with x hx
    have hx' := abs_le.mp hx
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -K) (b := x) (fun s _ ↦ hφ s)
      (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hx'.1] at h1
    have h2 : ∫ s, F x s ∂ν = ∫ s in Ioc (-K) x, φ' s := by
      change ∫ s, (Iic x).indicator φ' s ∂ν = _
      rw [integral_indicator measurableSet_Iic, hν, Measure.restrict_restrict measurableSet_Iic]
      congr 2
      ext s
      constructor
      · exact fun h ↦ ⟨h.2.1, h.1⟩
      · exact fun h ↦ ⟨h.2, h.1, h.2.trans hx'.2⟩
    rw [h2, h1]
    ring
  have e2 : ∫ x, (φ (-K) + ∫ s, F x s ∂ν) ∂P = (∫ _, φ (-K) ∂P) + ∫ x, ∫ s, F x s ∂ν ∂P :=
    integral_add (integrable_const _) hFi.integral_prod_left
  rw [integral_congr_ae e1, e2, integral_const, probReal_univ, one_smul, integral_integral_swap hFi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change ∫ x, (Iic x).indicator φ' s ∂P = φ' s * P.real (Ici s)
  have h1 (x : ℝ) : (Iic x).indicator φ' s = (Ici s).indicator (fun _ ↦ φ' s) x := by
    by_cases h : s ≤ x <;> simp [h]
  simp only [h1]
  rw [integral_indicator measurableSet_Ici, setIntegral_const]
  exact Complex.real_smul.trans (mul_comm _ _)

/-- **Integration by parts for two laws.** -/
theorem parts_two (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) {φ φ' : ℝ → ℂ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ') :
    ∫ x, φ x ∂P - ∫ x, φ x ∂R = ∫ x, φ' x * tails P R x := by
  have hi {Q : Measure ℝ} [IsProbabilityMeasure Q] :
      Integrable (fun s ↦ φ' s * (Q.real (Ici s) : ℂ)) (volume.restrict (Ioc (-K) K)) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound ((hc.measurable.mul
      (Complex.measurable_ofReal.comp (tail_measurable Q))).aestronglyMeasurable) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1 := hM s (Ioc_subset_Icc_self hs)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one).trans h1
  rw [parts_one hK hP hφ hc, parts_one hK hR hφ hc, add_sub_add_left_eq_sub, ← integral_sub hi hi]
  have e (s : ℝ) : φ' s * (P.real (Ici s) : ℂ) - φ' s * (R.real (Ici s) : ℂ) =
      φ' s * tails P R s := by rw [tails]; push_cast; ring
  simp only [e]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have h0 : tails P R x = 0 := by
    by_cases h1 : x ≤ -K
    · rw [tails, tail_left hP h1, tail_left hR h1, sub_self]
    · have h2 : K < x := by
        by_contra h3
        exact hx ⟨not_le.mp h1, not_lt.mp h3⟩
      rw [tails, tail_right hP h2, tail_right hR h2, sub_zero]
  rw [h0, Complex.ofReal_zero, mul_zero]

/-- **The difference of the transforms.** -/
theorem heat_sub (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) (T : ℝ) (z : ℂ) :
    heat P T z - heat R T z = T * tr volume (pw 1 (tails P R)) T z + z * tr volume (tails P R) T z := by
  have hd := tails_dens hK hP hR
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x))
      (Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (T * x + z)) x := by
    refine HasDerivAt.cexp ?_
    have h2 := ((((hasDerivAt_id x).pow 2).div_const 2).const_mul T).ofReal_comp
    have h3 := (hasDerivAt_id x).ofReal_comp.const_mul z
    refine (h2.add h3).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  rw [heat, heat, parts_two hK hP hR h1 (by fun_prop), tr, tr]
  have e1 : (T : ℂ) * ∫ x : ℝ, Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (pw 1 (tails P R) x : ℂ) =
      ∫ x : ℝ, T * (Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (pw 1 (tails P R) x : ℂ)) :=
    (integral_const_mul _ _).symm
  have e2 : z * ∫ x : ℝ, Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (tails P R x : ℂ) =
      ∫ x : ℝ, z * (Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (tails P R x : ℂ)) :=
    (integral_const_mul _ _).symm
  rw [e1, e2, ← integral_add (((hd.pw 1).integrable T z).const_mul _)
    ((hd.integrable T z).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [pw]
  push_cast
  ring

/-- **The difference of the critical values.** -/
theorem peak_sub (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) {T : ℝ} (hT : 0 < T)
    (z : ℂ) : Symm.peak P T z - Symm.peak R T z =
      Complex.I * (√T : ℝ) * Complex.exp (z ^ 2 / (2 * T)) * tr volume (tails P R) T z := by
  have hs : ((√T : ℝ) : ℂ) ^ 2 = T := by exact_mod_cast Real.sq_sqrt hT.le
  have hs0 : ((√T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ ↦ arc (turn T * x - z / turn T))
      (Complex.I * (√T : ℝ) * Complex.exp (z ^ 2 / (2 * T)) *
        Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x)) x := by
    have h2 : HasDerivAt (fun x : ℝ ↦ turn T * (x : ℂ) - z / turn T) (turn T) x := by
      refine (((hasDerivAt_id x).ofReal_comp.const_mul (turn T)).sub_const _).congr_deriv ?_
      push_cast
      ring
    refine ((arc_deriv (turn T * x - z / turn T)).comp_of_eq x h2 rfl).congr_deriv ?_
    have h5 : ((√T : ℝ) : ℂ) * ((√T : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs0
    have h4 : -(turn T * x - z / turn T) ^ 2 / 2 =
        z ^ 2 / (2 * T) + ((T * (x ^ 2 / 2) : ℝ) + z * x) := by
      have h6 : z / (Complex.I * (√T : ℝ)) = -(Complex.I * (z * ((√T : ℝ) : ℂ)⁻¹)) := by
        rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hs0)]
        linear_combination (z * ((√T : ℝ) : ℂ) * ((√T : ℝ) : ℂ)⁻¹) * Complex.I_sq - z * h5
      have h7 : z ^ 2 / (2 * (T : ℂ)) = (z * ((√T : ℝ) : ℂ)⁻¹) ^ 2 / 2 := by
        rw [← hs]; field_simp
      rw [turn_ofReal hT.le, h6, h7]
      push_cast
      linear_combination (-(((√T : ℝ) : ℂ) * x + z * ((√T : ℝ) : ℂ)⁻¹) ^ 2 / 2) * Complex.I_sq +
        x * z * h5 + x ^ 2 / 2 * hs
    rw [h4, Complex.exp_add, turn_ofReal hT.le]
    ring
  have h3 := parts_two hK hP hR h1 (by fun_prop)
  rw [Symm.peak, Symm.peak, crit, crit]
  refine h3.trans ?_
  rw [tr]
  have e1 : Complex.I * (√T : ℝ) * Complex.exp (z ^ 2 / (2 * T)) *
      ∫ x : ℝ, Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (tails P R x : ℂ) =
      ∫ x : ℝ, Complex.I * (√T : ℝ) * Complex.exp (z ^ 2 / (2 * T)) *
        (Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * (tails P R x : ℂ)) :=
    (integral_const_mul _ _).symm
  rw [e1]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_assoc _ _ _)

/-- If the tails agree almost everywhere the laws are equal. -/
theorem eq_of_tails (h : ∀ᵐ x : ℝ, tails P R x = 0) : P = R := by
  have hd : Dense {x : ℝ | tails P R x = 0} := Measure.dense_of_ae h
  have key {Q : Measure ℝ} [IsProbabilityMeasure Q] {x : ℝ} {u : ℕ → ℝ} (hu : StrictMono u)
      (hu1 : ∀ n, u n < x) (hu2 : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n ↦ Q (Ici (u n))) atTop (𝓝 (Q (Ici x))) := by
    have e : Ici x = ⋂ n, Ici (u n) := by
      ext y
      simp only [mem_Ici, mem_iInter]
      exact ⟨fun hy n ↦ (hu1 n).le.trans hy, fun hy ↦ le_of_tendsto' hu2 hy⟩
    rw [e]
    exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Ici.nullMeasurableSet)
      (fun m n hmn ↦ Ici_subset_Ici.mpr (hu.monotone hmn)) ⟨0, measure_ne_top _ _⟩
  refine Measure.ext_of_Ici P R fun x ↦ ?_
  obtain ⟨u, hu, hu1, hu2⟩ := hd.exists_seq_strictMono_tendsto x
  refine tendsto_nhds_unique (key hu (fun n ↦ (hu1 n).1) hu2) ((key (Q := R) hu
    (fun n ↦ (hu1 n).1) hu2).congr fun n ↦ ?_)
  have h1 : P.real (Ici (u n)) = R.real (Ici (u n)) := sub_eq_zero.mp (hu1 n).2
  exact ((measureReal_eq_measureReal_iff).mp h1).symm

end MMSE.Two
