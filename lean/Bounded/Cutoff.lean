import Bounded.ZeroCloud
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Coordinates cut off at a given scale. -/

noncomputable section
open Set Metric Real Filter Topology

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

namespace MMSE.Bounded

/-- A linear coordinate, cut off outside the disc of radius two. -/
theorem exists_unit_coordinate (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ (φ : ℂ → ℝ) (L : ℂ → ℂ →L[ℝ] ℝ) (K : ℝ), 0 < K ∧ Coordinate φ L 0 2 K K K ∧
      ∀ z, ‖z‖ ≤ 1 → φ z = ℓ z := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℂ → ℝ := fun z ↦ f z * ℓ z
  have hφ : ContDiff ℝ 2 φ := f.contDiff.mul ℓ.contDiff
  have hsupp : HasCompactSupport φ := f.hasCompactSupport.mul_right
  have hL : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hLs : HasCompactSupport (fderiv ℝ φ) := hsupp.fderiv ℝ
  obtain ⟨K₁, hK₁⟩ := hLs.exists_bound_of_continuous hL.continuous
  obtain ⟨K₂, hK₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hLs hL one_ne_zero
  obtain ⟨K₃, hK₃⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  have h1 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  have h3 : 0 ≤ K₃ := (norm_nonneg _).trans (hK₃ 0)
  refine ⟨φ, fderiv ℝ φ, K₁ + K₂ + K₃ + 1, by positivity, ⟨fun z ↦
    (hφ.differentiable (by norm_num) z).hasFDerivAt, fun z ↦ (hK₁ z).trans ?_, fun z w ↦ ?_,
    fun z hz ↦ ?_, fun z ↦ (hK₃ z).trans ?_⟩, fun z hz ↦ ?_⟩
  · linarith [K₂.coe_nonneg]
  · refine (hK₂.norm_sub_le z w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith
  · rw [dist_zero_right] at hz
    have hz' : z ∉ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff]; exact not_lt.mpr hz
    have h0 (w : ℂ) (hw : 2 ≤ ‖w‖) : φ w = 0 := by
      have : f w = 0 := f.zero_of_le_dist (by rw [dist_zero_right]; exact hw)
      simp only [φ, this, zero_mul]
    refine ⟨h0 z hz, ?_⟩
    -- the gradient is zero outside the disc, hence also on the circle
    have hmem : z ∈ closure (closedBall (0 : ℂ) 2)ᶜ := by
      rw [closure_compl, interior_closedBall _ two_ne_zero]; exact hz'
    have hc : IsClosed {w | fderiv ℝ φ w = 0} := isClosed_eq hL.continuous continuous_const
    refine closure_minimal (fun w hw ↦ ?_) hc hmem
    have hw' : (closedBall (0 : ℂ) 2)ᶜ ∈ 𝓝 w := isClosed_closedBall.isOpen_compl.mem_nhds hw
    have : φ =ᶠ[𝓝 w] fun _ ↦ 0 := eventually_of_mem hw' fun u hu ↦ h0 u (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hu; exact hu.le)
    rw [mem_setOf_eq, this.fderiv_eq]
    simp
  · linarith [K₂.coe_nonneg]
  · have : f z = 1 := f.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz)
    simp only [φ, this, one_mul]

/-- The same coordinate at scale `r` about `c`. -/
theorem Coordinate.scale {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {ρ M J Φ : ℝ}
    (h : Coordinate φ L 0 ρ M J Φ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Coordinate (fun z ↦ r * φ (r⁻¹ • (z - c))) (fun z ↦ L (r⁻¹ • (z - c))) c (ρ * r) M (J / r)
      (r * Φ) := by
  refine ⟨fun z ↦ ?_, fun z ↦ h.norm_le _, fun z w ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · have h1 : HasFDerivAt (fun z : ℂ ↦ r⁻¹ • (z - c))
        (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).sub_const c).const_smul r⁻¹
    have h2 := ((h.deriv (r⁻¹ • (z - c))).comp z h1).const_mul r
    convert h2 using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp
  · refine (h.lip _ _).trans (le_of_eq ?_)
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    field_simp
  · have h1 := h.zero (r⁻¹ • (z - c)) (by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm,
        ← div_eq_inv_mul, le_div_iff₀ hr]
      exact hz)
    exact ⟨by rw [h1.1, mul_zero], h1.2⟩
  · rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (h.bound _) hr.le

theorem Coordinate.neg {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {c : ℂ} {ρ M J Φ : ℝ}
    (h : Coordinate φ L c ρ M J Φ) : Coordinate (-φ) (-L) c ρ M J Φ := by
  refine ⟨fun z ↦ (h.deriv z).neg, fun z ↦ ?_, fun z w ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · rw [Pi.neg_apply, norm_neg]; exact h.norm_le z
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
    exact (norm_sub_rev _ _).le.trans (h.lip z w)
  · simp [h.zero z hz]
  · rw [Pi.neg_apply, abs_neg]; exact h.bound z

/-- A coordinate relative to `c`, equal to the linear one on the disc of radius `r` and zero
outside the disc of radius `2 r`. The constant does not depend on the disc. -/
theorem exists_coordinate (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → ∃ (φ : ℂ → ℝ) (L : ℂ → ℂ →L[ℝ] ℝ),
      Coordinate φ L c (2 * r) K (K / r) (r * K) ∧ ∀ z ∈ closedBall c r, φ z = ℓ (z - c) := by
  obtain ⟨φ, L, K, hK, hφ, hℓ⟩ := exists_unit_coordinate ℓ
  refine ⟨K, hK, fun c r hr ↦ ⟨_, _, hφ.scale c hr, fun z hz ↦ ?_⟩⟩
  dsimp only
  rw [hℓ _ (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_le_one hr]
    exact mem_closedBall_iff_norm.mp hz), map_smul, smul_eq_mul]
  field_simp

end MMSE.Bounded
