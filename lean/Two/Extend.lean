import Two.Osgood
import Two.Solve
import Two.Params
import Bounded.Late

/-! A zero of the transform of a law, extended holomorphically to complex times near a late time. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The sign and unit of the weights. -/
def sgn (j : ℤ) : ℂ := (-1) ^ j * Complex.I

theorem sgn_ne (j : ℤ) : sgn j ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) Complex.I_ne_zero

theorem norm_sgn (j : ℤ) : ‖sgn j‖ = 1 := by
  rw [sgn, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I, one_mul]

theorem cosh_height (j : ℤ) : Complex.cosh ((height j : ℝ) * Complex.I) = 0 := by
  have h1 := Complex.cosh_sq ((height j : ℝ) * Complex.I)
  have h2 : (((-1 : ℂ)) ^ j) ^ 2 = 1 := by
    rw [sq, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  rw [sinh_height, mul_pow, Complex.I_sq, h2, one_mul, neg_add_cancel] at h1
  exact pow_eq_zero_iff two_ne_zero |>.mp h1

theorem cosh_shift (j : ℤ) (x : ℂ) :
    Complex.cosh ((height j : ℝ) * Complex.I + x) = sgn j * Complex.sinh x := by
  rw [Complex.cosh_add, cosh_height, sinh_height, sgn]; ring

theorem sinh_shift (j : ℤ) (x : ℂ) :
    Complex.sinh ((height j : ℝ) * Complex.I + x) = sgn j * Complex.cosh x := by
  rw [Complex.sinh_add, cosh_height, sinh_height, sgn]; ring

theorem norm_cosh_sub_cosh_le {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖Complex.cosh x - Complex.cosh y‖ ≤ Real.exp M * ‖x - y‖ := by
  have h1 := norm_exp_sub_exp_le hx hy
  have h2 := norm_exp_sub_exp_le (M := M) (x := -x) (y := -y) (by rwa [norm_neg]) (by rwa [norm_neg])
  have e : -x - -y = -(x - y) := by ring
  rw [e, norm_neg] at h2
  have e1 : Complex.cosh x - Complex.cosh y = ((Complex.exp x - Complex.exp y) +
      (Complex.exp (-x) - Complex.exp (-y))) / 2 := by
    rw [Complex.cosh, Complex.cosh]; ring
  rw [e1, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_cosh_sub_one_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖Complex.cosh x - 1‖ ≤ 2 * ‖x‖ := by
  have h1 := Complex.norm_exp_sub_one_le hx
  have h2 := Complex.norm_exp_sub_one_le (x := -x) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have e1 : Complex.cosh x - 1 = ((Complex.exp x - 1) + (Complex.exp (-x) - 1)) / 2 := by
    rw [Complex.cosh]; ring
  rw [e1, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith)

/-- The transform at complex times is the sum of the two halves. -/
theorem cheat_halves {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K : ℝ} (h : Ends ρ K) (t z : ℂ) :
    cheat (posHalf ρ) t z + cheat (negHalf ρ) t z = cheat ρ t z := by
  have hi {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ K) :
      Integrable (fun x : ℝ ↦ (1 : ℂ) * Complex.exp (t * ((0 * x + x ^ 2 / 2 : ℝ) : ℂ) + z * (x : ℂ))) μ :=
    integrable_term hμ (a := fun _ ↦ 1) (p := fun x ↦ 0 * x + x ^ 2 / 2) (q := fun x ↦ x)
      (by fun_prop) (by fun_prop) (by fun_prop) t z
  have h1 := integral_add_measure (hi h.halves.abs_right) (hi h.halves.abs_left)
  rw [half_add_half] at h1
  exact h1.symm

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- During one unit of time the shift moves linearly and the half gap is constant, up to the
variances. -/
theorem drift_near (h : Balance p n K b a a') : ∃ C T₁, 0 ≤ C ∧ b < T₁ ∧ ∀ T, T₁ ≤ T →
    ∀ t ∈ Icc (-1 : ℝ) 1, spread p n a (T + t) ≤ C * spread p n a T ∧
      |a (T + t) - (a T - middle p n a T * t)| ≤ C * spread p n a T ∧
      |halfGap p n a (T + t) - halfGap p n a T| ≤ C * spread p n a T := by
  have hK := h.pos
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  set E := Real.exp ((2 * K * (K + K / 8) + K ^ 2) * 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set c := 1 / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  set D := (K + K / 8) * E with hD
  have hD0 : 0 < D := by positivity
  refine ⟨E + (c * E + D) + D, T₁ + 1, by positivity, by linarith, fun T hT t ht ↦ ?_⟩
  have hv0 := h.spread_nonneg T
  have hin (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : T₁ ≤ T + s := by linarith [hs.1]
  have sp (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : spread p n a (T + s) ≤ E * spread p n a T :=
    h.spread_window (q := 1) zero_le_one (by linarith)
      (fun t ht ↦ (hl t (by linarith [ht.1])).1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the means
  have dm (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ∃ x y, HasDerivAt (mean p a) x (T + s) ∧
      HasDerivAt (mean n a) y (T + s) ∧ |x| + |y| ≤ D * spread p n a T := by
    have h1 := hl (T + s) (hin s hs)
    obtain ⟨x, dx, bx⟩ := hasDerivAt_mean_abs h.abs_right h.shift h.cont (hT₁.trans_le (hin s hs)) h1.1
    obtain ⟨y, dy, by'⟩ := hasDerivAt_mean_abs h.abs_left h.shift h.cont (hT₁.trans_le (hin s hs)) h1.1
    refine ⟨x, y, dx, dy, ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (sp s hs) (by positivity : 0 ≤ K + K / 8)
    have h3 : spread p n a (T + s) = var p a (T + s) + var n a (T + s) := rfl
    rw [h3] at h2
    rw [hD]
    linarith
  choose! x y dx dy bxy using dm
  have z0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have comp {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' (T + s)) :
      HasDerivAt (fun s ↦ f (T + s)) f' s := by
    simpa using hf.comp_const_add T s
  have small {f f' : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
      (hf : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' s) s ∧ |f' s| ≤ B) (s : ℝ)
      (hs : s ∈ Icc (-1 : ℝ) 1) : |f s - f 0| ≤ B := by
    have h1 := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := B)
      (fun u hu ↦ (hf u hu).1.hasDerivWithinAt) (fun u hu ↦ (hf u hu).2) z0 hs
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right hB (abs_le.mpr hs))
  have hDv : 0 ≤ D * spread p n a T := by positivity
  have hEv : 0 ≤ E * spread p n a T := by positivity
  have hcv : 0 ≤ c * E * spread p n a T := by positivity
  have hmid : ∀ s ∈ Icc (-1 : ℝ) 1, |middle p n a (T + s) - middle p n a T| ≤ D * spread p n a T := by
    intro s hs
    have := small (f := fun s ↦ middle p n a (T + s)) (f' := fun s ↦ (x s + y s) / 2) hDv
      (fun u hu ↦ ⟨((comp (dx u hu)).add (comp (dy u hu))).div_const 2, by
        rw [abs_div, abs_two]
        linarith [abs_add_le (x u) (y u), bxy u hu, abs_nonneg (x u), abs_nonneg (y u)]⟩) s hs
    simpa using this
  have hgap : ∀ s ∈ Icc (-1 : ℝ) 1, |halfGap p n a (T + s) - halfGap p n a T| ≤
      D * spread p n a T := by
    intro s hs
    have := small (f := fun s ↦ halfGap p n a (T + s)) (f' := fun s ↦ (x s - y s) / 2) hDv
      (fun u hu ↦ ⟨((comp (dx u hu)).sub (comp (dy u hu))).div_const 2, by
        rw [abs_div, abs_two]
        linarith [abs_sub (x u) (y u), bxy u hu, abs_nonneg (x u), abs_nonneg (y u)]⟩) s hs
    simpa using this
  have hsh := small (f := fun s ↦ a (T + s) + middle p n a T * s)
    (f' := fun s ↦ a' (T + s) + middle p n a T) (add_nonneg hcv hDv) (fun u hu ↦ by
      obtain ⟨-, l2, l3⟩ := hl (T + u) (hin u hu)
      have l2 := abs_le.mp l2
      have l3 := abs_le.mp l3
      have hb' := hT₁.trans_le (hin u hu)
      refine ⟨((comp (h.shift _ hb')).add ((hasDerivAt_id u).const_mul _)).congr_deriv (by ring), ?_⟩
      have h1 := h.abs_velocity hb' (by linarith)
      have h2 := hmid u hu
      have h3 : a' (T + u) + middle p n a T = (a' (T + u) + (mean p a (T + u) + mean n a (T + u)) / 2) -
          (middle p n a (T + u) - middle p n a T) := by rw [middle, middle]; ring
      have h4 := mul_le_mul_of_nonneg_left (sp u hu) hc0.le
      have h5 : var p a (T + u) + var n a (T + u) = spread p n a (T + u) := rfl
      rw [← hc, h5] at h1
      change |a' (T + u) + middle p n a T| ≤ _
      rw [h3]
      refine (abs_sub _ _).trans ?_
      linarith) t ht
  refine ⟨(sp t ht).trans (by linarith), ?_, (hgap t ht).trans (by linarith)⟩
  have e : a (T + t) - (a T - middle p n a T * t) =
      a (T + t) + middle p n a T * t - (a (T + 0) + middle p n a T * 0) := by
    rw [add_zero, mul_zero]; ring
  rw [e]
  refine hsh.trans ?_
  linarith

end MMSE.Two
