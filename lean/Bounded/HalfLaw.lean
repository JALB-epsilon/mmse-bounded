import Bounded.Backward
import Bounded.Half
import Bounded.Reflect

/-! The bounds for one half of a law, with the cost given by the variance at later times. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K b : ℝ} {α α' : ℝ → ℝ}

theorem cfactor_conj (μ : Measure ℝ) (k m t : ℝ) (u : ℂ) :
    cfactor μ 1 k m t (conj u) = conj (cfactor μ 1 k m t u) := by
  unfold cfactor expInt
  refine Eq.trans ?_ (integral_conj (𝕜 := ℂ) (μ := μ))
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [map_mul, map_one, ← Complex.exp_conj, map_add, Complex.conj_ofReal]

theorem cfactor_real (μ : Measure ℝ) (k m t p : ℝ) :
    (cfactor μ 1 k m t p).re = ‖cfactor μ 1 k m t p‖ := by
  have e : cfactor μ 1 k m t p
      = ((∫ x, exp (t * (1 * k * (x - m) + (x - m) ^ 2 / 2) + p * (x - m)) ∂μ : ℝ) : ℂ) := by
    rw [cfactor, expInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    push_cast
    rw [one_mul]
  rw [e, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg fun x ↦ (exp_pos _).le

theorem norm_cfactor_total (hK : ∀ᵐ x ∂μ, |x| ≤ K) {k m t : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 2 * K)
    (hm : |m| ≤ K) (ht : 0 ≤ t) (u : ℂ) :
    ‖cfactor μ 1 k m t u‖ ≤ exp (2 * K * ‖u‖ + 6 * K ^ 2 * t) := by
  have hK0 : 0 ≤ K := (abs_nonneg m).trans hm
  have h1 : ∀ᵐ x ∂μ, ‖(1 : ℂ) * Complex.exp (t * ((1 * k * (x - m) + (x - m) ^ 2 / 2 : ℝ) : ℂ) +
      u * ((x - m : ℝ) : ℂ))‖ ≤ exp (2 * K * ‖u‖ + 6 * K ^ 2 * t) := by
    filter_upwards [hK] with x hx
    have h2 : |x - m| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
    rw [one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ((norm_add_le _ _).trans ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht, Real.norm_eq_abs, Real.norm_eq_abs, add_comm]
    refine add_le_add ?_ ?_
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) ht
      rw [one_mul, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (by positivity : 0 ≤ (x - m) ^ 2 / 2)]
      have h3 : k * |x - m| ≤ 2 * K * (2 * K) := mul_le_mul hk' h2 (abs_nonneg _) (by positivity)
      have h4 : (x - m) ^ 2 ≤ (2 * K) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h2).1])
        (abs_le.mp h2).2
      nlinarith
  have := norm_integral_le_of_norm_le_const h1
  simpa [cfactor, expInt] using this

theorem half_law (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K) (hb : b < 0)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) (h00 : α 0 = 0)
    {B h k c κ A J R N : ℝ} (hh : 2 ≤ h) (hB : ∀ t ∈ Icc 0 h, |α' t| ≤ B)
    (hk : c + mean μ α h / 2 ≤ k) (hκ : κ ≤ 2 * k - mean μ α h) (hc : 0 ≤ c) (hk0 : 0 ≤ k)
    (hkK : k ≤ 2 * K) (hJ : 0 ≤ J) (hA0 : 0 ≤ A) (hR : 0 ≤ R)
    (hlarge : A * R + J * R * (k + K) ≤ h * (mean μ α h - B))
    (hN : cost K B * (1 + ∫ s in (0 : ℝ)..h, s * var μ α s) ≤ N) :
    Half k c κ A J (2 * K + 6 * K ^ 2 * J) R N (cfactor μ 1 k (mean μ α h)) := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hm := abs_mean_le hK α h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hm
  have hAR : 0 ≤ A * R := by positivity
  have hup : ∀ t ∈ Icc 0 (J * R), ∀ u : ℂ, -(c * t) ≤ u.re → u.re ≤ A * R →
      ‖cfactor μ 1 k (mean μ α h) t u‖ ≤ exp N := fun t ht u hu hu' ↦ by
    rw [cfactor_ofReal]
    exact (norm_factor_le hμ hb hα hα' h00 hh hB hk hc ht.1 ht.2 hu hu' hlarge).trans
      (exp_le_exp.mpr hN)
  refine ⟨?_, fun t u ↦ cfactor_conj μ k _ t u, hup, fun t ht p ↦ ?_, fun t ht u hu ↦ ?_,
    fun s hs r hr hsr u hu hu' ↦ ?_, fun t ht u ↦ ?_⟩
  · have := heat_cfactor hK 1 k (mean μ α h)
    rwa [one_mul] at this
  · rw [cfactor_real, cfactor_ofReal]
    exact (exp_le_exp.mpr (neg_le_neg hN)).trans
      (le_factor hK hb hα hα' h00 (by linarith) hB ht.1 1 k p)
  · rw [cfactor_ofReal]
    refine (norm_opposite_left_le hμ hu).trans ?_
    have h1 := hup t ht 0 (by simpa using mul_nonneg hc ht.1) (by simpa using hAR)
    rw [cfactor_ofReal] at h1
    have h2 : (2 * k - mean μ α h) * u.re ≤ κ * u.re := mul_le_mul_of_nonpos_right hκ hu
    calc _ ≤ exp (κ * u.re) * exp N := mul_le_mul (exp_le_exp.mpr h2) h1 (norm_nonneg _)
          (exp_pos _).le
      _ = _ := by rw [← exp_add, add_comm]
  · obtain ⟨y, hy, hle⟩ := exists_backward hK k (mean μ α h) (M := exp N) hs.1 hsr u fun y ↦ by
      refine hup s hs _ ?_ ?_
      · simp only; nlinarith [mul_nonneg hc hs.1]
      · simp only; nlinarith [mul_nonneg hk0 hs.1]
    refine ⟨y, hy, hle.trans (le_of_eq ?_)⟩
    rw [← exp_add, ← sub_eq_add_neg]
  · refine (norm_cfactor_total hK hk0 hkK hm ht.1 u).trans (exp_le_exp.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 6 * K ^ 2)
    have h2 : 0 ≤ 6 * K ^ 2 * J * ‖u‖ + 2 * K * R := by positivity
    nlinarith

end MMSE.Bounded.Tilt
