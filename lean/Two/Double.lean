import Two.Root
import Two.Tails
import Match.Shift

/-! Near a zero of the transform the critical value has a double zero after subtraction of its
value. Equal weights and equal critical values turn a zero of the difference of two laws into an
equation between two square roots. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance MMSE.Symm

variable {ρ P R : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
  [IsProbabilityMeasure R] {K T σ : ℝ} {z y s w : ℂ}

/-- The transform with the Gaussian factor, seen from a point. -/
def bell (ρ : Measure ℝ) (T : ℝ) (z s : ℂ) : ℂ :=
  Complex.exp ((z + s) ^ 2 / (2 * T)) * heat ρ T (z + s)

/-- The normalized second derivative of the critical value. -/
def curv (ρ : Measure ℝ) (T : ℝ) (z s : ℂ) : ℂ := deriv (bell ρ T z) s / weight ρ T z

theorem bell_deriv (hρ : IsCompact ρ.support) (T : ℝ) (z s : ℂ) :
    HasDerivAt (bell ρ T z) (Complex.exp ((z + s) ^ 2 / (2 * T)) *
      ((z + s) / T * heat ρ T (z + s) + deriv (heat ρ T) (z + s))) s := by
  have h0 : HasDerivAt (fun s : ℂ ↦ z + s) 1 s := (hasDerivAt_id s).const_add z
  have h1 : HasDerivAt (heat ρ T) (deriv (heat ρ T) (z + s)) (z + s) :=
    (Symm.heat_deriv hρ T (z + s)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s ↦ heat ρ T (z + s)) (deriv (heat ρ T) (z + s)) s := by
    simpa using h1.comp_of_eq s h0 rfl
  refine (((h0.pow 2).div_const (2 * T : ℂ)).cexp.mul h2).congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

omit [IsProbabilityMeasure ρ] in
theorem bell_zero (h0 : heat ρ T z = 0) : bell ρ T z 0 = 0 := by rw [bell, add_zero, h0, mul_zero]

theorem bell_weight (hρ : IsCompact ρ.support) (h0 : heat ρ T z = 0) :
    deriv (bell ρ T z) 0 = weight ρ T z := by
  rw [(bell_deriv hρ T z 0).deriv, add_zero, h0, mul_zero, zero_add, weight]

/-- The derivative of the critical value in the space variable. -/
theorem peak_deriv (hρ : IsCompact ρ.support) (hT : 0 < T) (z : ℂ) :
    HasDerivAt (Symm.peak ρ T) (Complex.I / (√T : ℝ) *
      (Complex.exp (z ^ 2 / (2 * T)) * heat ρ T z)) z := by
  obtain ⟨K, hK0, hK⟩ := exists_width hρ
  have hs : ((√T : ℝ) : ℂ) ^ 2 = T := by exact_mod_cast Real.sq_sqrt hT.le
  have hs0 : ((√T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hd : HasDerivAt (fun z : ℂ ↦ (turn T, z / turn T)) ((0 : ℂ), 1 / turn T) z :=
    (hasDerivAt_const z (turn T)).prodMk ((hasDerivAt_id z).div_const _)
  have h1 := (crit_fderiv hρ (turn T, z / turn T)).comp_hasDerivAt z hd
  refine h1.congr_deriv ?_
  have hc : Continuous fun x : ℝ ↦ Complex.exp (-((turn T * x - z / turn T) ^ 2) / 2) •
      ((x : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ) := by fun_prop
  have hint {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
      Integrable f ρ := by
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      hf.continuousOn
    exact Integrable.mono' (integrable_const D) (hf.aestronglyMeasurable)
      (hK.mono fun x hx ↦ hD x (abs_le.mp hx))
  refine (ContinuousLinearMap.integral_apply (hint hc) (0, 1 / turn T)).trans ?_
  have h2 (x : ℝ) : (Complex.exp (-((turn T * x - z / turn T) ^ 2) / 2) •
      ((x : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ)) (0, 1 / turn T) =
      Complex.I / (√T : ℝ) * Complex.exp (z ^ 2 / (2 * T)) *
        Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) := by
    have h5 : ((√T : ℝ) : ℂ) * ((√T : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs0
    have h6 : z / (Complex.I * (√T : ℝ)) = -(Complex.I * (z * ((√T : ℝ) : ℂ)⁻¹)) := by
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hs0)]
      linear_combination (z * ((√T : ℝ) : ℂ) * ((√T : ℝ) : ℂ)⁻¹) * Complex.I_sq - z * h5
    have h4 : -(turn T * x - z / turn T) ^ 2 / 2 =
        z ^ 2 / (2 * T) + ((T * (x ^ 2 / 2) : ℝ) + z * x) := by
      have h7 : z ^ 2 / (2 * (T : ℂ)) = (z * ((√T : ℝ) : ℂ)⁻¹) ^ 2 / 2 := by
        rw [← hs]; field_simp
      rw [turn_ofReal hT.le, h6, h7]
      push_cast
      linear_combination (-(((√T : ℝ) : ℂ) * x + z * ((√T : ℝ) : ℂ)⁻¹) ^ 2 / 2) * Complex.I_sq +
        x * z * h5 + x ^ 2 / 2 * hs
    have h8 : 1 / turn T = -(Complex.I / (√T : ℝ)) := by
      rw [turn_ofReal hT.le, one_div, mul_inv, Complex.inv_I, div_eq_mul_inv, neg_mul]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [h4, h8, Complex.exp_add]
    ring
  rw [← mul_assoc]
  exact (integral_congr_ae (Eventually.of_forall h2)).trans (integral_const_mul _ _)

/-- The square of the root of the second derivative is the critical value. -/
theorem root_peak (hρ : IsCompact ρ.support) (hT : 0 < T) (h0 : heat ρ T z = 0)
    (hW : weight ρ T z ≠ 0) (hu : Unit (curv ρ T z) σ) (hs : s ∈ ball (0 : ℂ) σ) :
    Complex.I / (√T : ℝ) * weight ρ T z * root (curv ρ T z) s ^ 2 =
      2 * (Symm.peak ρ T (z + s) - Symm.peak ρ T z) := by
  have hc0 : Complex.I / ((√T : ℝ) : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (Real.sqrt_pos.mpr hT).ne')
  set c := Complex.I / ((√T : ℝ) : ℂ)
  set W := weight ρ T z
  have h1 (s : ℂ) : HasDerivAt (fun s ↦ (Symm.peak ρ T (z + s) - Symm.peak ρ T z) / (c * W))
      (bell ρ T z s / W) s := by
    have h2 : HasDerivAt (fun s ↦ Symm.peak ρ T (z + s)) (c * bell ρ T z s) s := by
      simpa using (peak_deriv hρ hT (z + s)).comp_of_eq s ((hasDerivAt_id s).const_add z) rfl
    refine ((h2.sub_const _).div_const (c * W)).congr_deriv ?_
    field_simp
  have h2 := hu.root_sq (H := fun s ↦ (Symm.peak ρ T (z + s) - Symm.peak ρ T z) / (c * W))
    (H' := fun s ↦ bell ρ T z s / W) (fun s _ ↦ h1 s)
    (fun s _ ↦ (bell_deriv hρ T z s).differentiableAt.hasDerivAt.div_const W)
    (by simp) (by simp [bell_zero h0]) hs
  rw [h2]
  field_simp

/-- **From roots to a zero of the difference.** -/
theorem tails_zero (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) (hT : 0 < T)
    (hz : heat P T z = 0) (hy : heat R T y = 0) (hW : weight P T z = weight R T y)
    (hpk : Symm.peak P T z = Symm.peak R T y) (h0 : weight P T z ≠ 0)
    (u1 : Unit (curv P T z) σ) (u2 : Unit (curv R T y) σ) (hw : w ∈ ball (0 : ℂ) σ)
    (hw' : w + (z - y) ∈ ball (0 : ℂ) σ)
    (h : root (curv P T z) w = -root (curv R T y) (w + (z - y))) :
    tr volume (tails P R) T (z + w) = 0 := by
  have h1 := root_peak (compact_of_bound hP) hT hz h0 u1 hw
  have h2 := root_peak (compact_of_bound hR) hT hy (hW ▸ h0) u2 hw'
  rw [h, neg_sq, hW, h2] at h1
  have e : y + (w + (z - y)) = z + w := by ring
  rw [e, hpk] at h1
  have h3 := peak_sub hK hP hR hT (z + w)
  have h4 : Symm.peak P T (z + w) - Symm.peak R T (z + w) = 0 := by linear_combination -h1 / 2
  rw [h4] at h3
  have hs0 : ((√T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  exact (mul_eq_zero.mp h3.symm).resolve_left
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hs0) (Complex.exp_ne_zero _))

end MMSE.Two
