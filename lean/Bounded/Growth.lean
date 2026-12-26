import Bounded.Variance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The mean of a tilted law on `[0, K]` grows at least like a constant times its
variance. As the mean is at most `K`, the integral of the variance is bounded. -/

noncomputable section
open MeasureTheory Real Set Filter

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {K b : ℝ} {α α' : ℝ → ℝ}

/-- Lower bound for the derivative of the mean. -/
theorem hasDerivAt_mean (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) {t : ℝ}
    (ht : b < t) :
    ∃ m', HasDerivAt (mean μ α) m' t ∧ (mean μ α t / 2 + α' t) * var μ α t ≤ m' := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  have h0 := mom_zero_pos hK α t
  have hd (j : ℕ) := hasDerivAt_mom (μ := μ) hK hα hα' j ht
  refine ⟨_, (hd 1).div (hd 0) h0.ne', ?_⟩
  have cψ := continuous_psi α t
  set m := mean μ α t with hmdef
  set β := α' t
  have key : (m / 2 + β) * var μ α t ≤
      (∫ x, ((x - m) ^ 2 * ((x + m) / 2 + β)) * exp (psi α t x) ∂μ) / mom μ α 0 t := by
    rw [var_eq hK, ← hmdef, ← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono_ae (integrable_cont hK (by fun_prop))
      (integrable_cont hK (by fun_prop)) ?_) h0.le
    filter_upwards [hμ] with x hx
    have : 0 ≤ (x - m) ^ 2 * exp (psi α t x) := by positivity
    nlinarith [mul_nonneg this hx.1]
  refine key.trans (le_of_eq ?_)
  let c : ℕ → ℝ := fun j ↦ match j with
    | 0 => m ^ 3 / 2 + β * m ^ 2
    | 1 => -(m ^ 2 / 2) - 2 * m * β
    | 2 => β - m / 2
    | _ => 1 / 2
  have e : ∫ x, ((x - m) ^ 2 * ((x + m) / 2 + β)) * exp (psi α t x) ∂μ
      = ∑ j ∈ Finset.range 4, c j * mom μ α j t := by
    rw [← integral_poly hK α t c 4]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
    ring
  have h1 : mom μ α 1 t = m * mom μ α 0 t := by rw [hmdef, mean, div_mul_cancel₀ _ h0.ne']
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, zero_add]
  rw [h1]
  field_simp
  ring

/-- The integral of the variance is at most the growth of the mean, up to a constant. -/
theorem integral_var_le (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) {c r h : ℝ}
    (hr : b < r) (hrh : r ≤ h) (hc : ∀ t ∈ Icc r h, c ≤ mean μ α t / 2 + α' t) :
    c * ∫ t in r..h, var μ α t ≤ mean μ α h - mean μ α r := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  choose! m' hm' hb using fun t (ht : b < t) ↦ hasDerivAt_mean (μ := μ) hμ hα hα' ht
  have hcont : ContinuousOn (fun t ↦ c * var μ α t) (Icc r h) := fun t ht ↦ by
    obtain ⟨v', h1, -⟩ := hasDerivAt_var (μ := μ) hK hα hα' (hr.trans_le ht.1) le_rfl
    exact (continuousAt_const.mul h1.continuousAt).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hrh
    (fun t ht ↦ (hm' t (hr.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hm' t (hr.trans_le ht.1.le)).hasDerivWithinAt)
    hcont.integrableOn_Icc
    (fun t ht ↦ (mul_le_mul_of_nonneg_right (hc t ⟨ht.1.le, ht.2.le⟩)
      (var_nonneg hK α t)).trans (hb t (hr.trans_le ht.1.le)))

/-- The variance is integrable on a late half line. -/
theorem integrableOn_var (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) {c r : ℝ}
    (hr : b < r) (hc0 : 0 < c) (hc : ∀ t, r ≤ t → c ≤ mean μ α t / 2 + α' t) :
    IntegrableOn (var μ α) (Ioi r) := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hcont : ContinuousOn (var μ α) (Ici r) := fun t ht ↦ by
    obtain ⟨v', h1, -⟩ := hasDerivAt_var (μ := μ) hK hα hα' (hr.trans_le ht) le_rfl
    exact h1.continuousAt.continuousWithinAt
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * K / c) r (b := fun h ↦ h)
    (l := atTop) (fun h ↦ ?_) tendsto_id ?_
  · exact ((hcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [eventually_ge_atTop r] with h hh
    have h1 := integral_var_le (μ := μ) hμ hα hα' hr hh fun t ht ↦ hc t ht.1
    have h2 := abs_le.mp (abs_mean_le hK α h)
    have h3 := abs_le.mp (abs_mean_le hK α r)
    simp only [Real.norm_of_nonneg (var_nonneg hK α _)]
    rw [le_div_iff₀ hc0]
    linarith [h2.2, h3.1]

end MMSE.Bounded.Tilt
