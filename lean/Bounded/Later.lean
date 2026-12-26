import Bounded.Variance

/-! The two factors of the heat solution, bounded by later values of the variance.

For a law on `[0, K]` with mean `m` at time `h`, the factor is
`g t u = ∫ exp (u (x - m) + t (k (x - m) + (x - m) ^ 2 / 2))`.
The bounds use only the integral of `s * var s` over `[0, h]`. A law on `[-K, 0]`
is treated by reflection. -/

noncomputable section
open MeasureTheory Real Set Filter

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} {K b : ℝ} {α α' : ℝ → ℝ}

/-- One factor of the solution, with sign `σ` of its drift. -/
def factor (μ : Measure ℝ) (σ k m t : ℝ) (u : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (u * (x - m : ℝ) + (t * (σ * k * (x - m) + (x - m) ^ 2 / 2) : ℝ)) ∂μ

theorem const_mul_integral (μ : Measure ℝ) (c : ℂ) (f : ℝ → ℂ) :
    c * ∫ x, f x ∂μ = ∫ x, c * f x ∂μ := (integral_const_mul c f).symm

/-- The constant in the bounds. -/
def cost (K A : ℝ) : ℝ := exp (2 * K * (K + A) + K ^ 2) + (K + A) ^ 2

theorem abs_shift_le (hb : b < 0) (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (h00 : α 0 = 0)
    {A h : ℝ} (hh : 0 ≤ h) (hA : ∀ t ∈ Icc 0 h, |α' t| ≤ A) : |α h| ≤ A * h := by
  have h1 := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := α) (f' := α')
    (C := A) (x := 0) (y := h)
    (fun x hx ↦ (hα x (hb.trans_le hx.1)).hasDerivWithinAt) hA ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩
  simpa [h00, abs_of_nonneg hh] using h1

variable [IsProbabilityMeasure μ]

/-- Upper bound in a half plane that extends to the left as `t` grows. -/
theorem norm_factor_le (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K) (hb : b < 0)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) (h00 : α 0 = 0)
    {A h k c U T t : ℝ} {u : ℂ} (hh : 2 ≤ h) (hA : ∀ t ∈ Icc 0 h, |α' t| ≤ A)
    (hk : c + mean μ α h / 2 ≤ k) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hu : -(c * t) ≤ u.re) (huU : u.re ≤ U) (hlarge : U + T * (k + K) ≤ h * (mean μ α h - A)) :
    ‖factor μ 1 k (mean μ α h) t u‖
      ≤ exp (cost K A * (1 + ∫ s in (0 : ℝ)..h, s * var μ α s)) := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hh0 : 0 ≤ h := by linarith
  have hαh := abs_shift_le hb hα h00 hh0 hA
  have hv := var_nonneg hK α h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (abs_mean_le hK α h)
  set m := mean μ α h with hm
  have hmK : m ≤ K := (le_abs_self _).trans (abs_mean_le hK α h)
  have h1 : ‖factor μ 1 k m t u‖ ≤ 1 + exp (h * var μ α h / 2) := by
    refine norm_integral_exp_le hK α h (by fun_prop) ?_
    filter_upwards [hμ] with x hx
    have hre : (u * (x - m : ℝ) + (t * (1 * k * (x - m) + (x - m) ^ 2 / 2) : ℝ)).re
        = (x - m) * (u.re + t * (k + (x - m) / 2)) := by
      rw [Complex.add_re, Complex.re_mul_ofReal, Complex.ofReal_re]; ring
    rw [hre]
    have hf : c ≤ k + (x - m) / 2 := by linarith [hx.1]
    have hf0 : 0 ≤ u.re + t * (k + (x - m) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hf ht0]
    rcases le_total x m with hxm | hxm
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf0).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have e : psi α h x - psi α h m = (x - m) * (h * ((x + m) / 2) + α h) := by
        unfold psi; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have a1 : t * (k + (x - m) / 2) ≤ T * (k + K) := by
        refine mul_le_mul htT ?_ (hc.trans hf) (ht0.trans htT)
        have := (abs_le.mp (abs_mean_le hK α h)).1
        have := hx.2
        have hm0 : 0 ≤ m := by
          rw [hm, mean]
          refine div_nonneg (integral_nonneg_of_ae ?_) (mom_zero_pos hK α h).le
          filter_upwards [hμ] with y hy
          simp only [pow_one, Pi.zero_apply]
          exact mul_nonneg hy.1 (exp_pos _).le
        linarith
      have a2 : h * m ≤ h * ((x + m) / 2) := mul_le_mul_of_nonneg_left (by linarith) hh0
      have a3 := (abs_le.mp hαh).1
      linarith
  have h2 := mul_var_le (μ := μ) hK hb hα hα' hh hA
  set I := ∫ s in (0 : ℝ)..h, s * var μ α s with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hh0 fun s hs ↦
    mul_nonneg hs.1 (var_nonneg hK α s)
  set E := exp (2 * K * (K + A) + K ^ 2) with hE
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 ⟨le_rfl, hh0⟩)
  have hE1 : 1 ≤ E := one_le_exp (by positivity)
  refine h1.trans ?_
  have h3 : 1 + exp (h * var μ α h / 2) ≤ exp (1 + h * var μ α h / 2) := by
    have h4 : 1 ≤ exp (h * var μ α h / 2) := one_le_exp (by positivity)
    have h5 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    rw [exp_add]
    nlinarith
  refine h3.trans (exp_le_exp.mpr ?_)
  have h6 : 0 ≤ (K + A) ^ 2 * (1 + I) := by positivity
  have : cost K A * (1 + I) = E + E * I + (K + A) ^ 2 * (1 + I) := by unfold cost; ring
  linarith

/-- Lower bound on the real axis. -/
theorem le_factor (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hb : b < 0)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) (h00 : α 0 = 0)
    {A h t : ℝ} (hh : 0 ≤ h) (hA : ∀ t ∈ Icc 0 h, |α' t| ≤ A) (ht0 : 0 ≤ t) (σ k p : ℝ) :
    exp (-(cost K A * (1 + ∫ s in (0 : ℝ)..h, s * var μ α s)))
      ≤ ‖factor μ σ k (mean μ α h) t p‖ := by
  set m := mean μ α h with hm
  have e : factor μ σ k m t p
      = ((∫ x, exp ((p + t * (σ * k)) * (x - m) + t / 2 * (x - m) ^ 2) ∂μ : ℝ) : ℂ) := by
    rw [factor, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    push_cast
    congr 1
    ring
  have h1 := le_integral_exp hK α h (p + t * (σ * k)) (q := t / 2) (by positivity)
    (var_nonneg hK α h)
  rw [← hm] at h1
  rw [e, Complex.norm_real, Real.norm_of_nonneg ((exp_pos _).le.trans h1)]
  refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) h1
  have h2 := entropy_le (μ := μ) hK hb hα hα' hh hA h00
  rw [entropy_zero h00, sub_zero] at h2
  have hI0 : 0 ≤ ∫ s in (0 : ℝ)..h, s * var μ α s :=
    intervalIntegral.integral_nonneg hh fun s hs ↦ mul_nonneg hs.1 (var_nonneg hK α s)
  refine h2.trans ?_
  unfold cost
  nlinarith [exp_pos (2 * K * (K + A) + K ^ 2), sq_nonneg (K + A),
    mul_nonneg (exp_pos (2 * K * (K + A) + K ^ 2)).le hI0]

/-- The factor of the opposite half is exponentially small on this side. -/
theorem norm_opposite_le (hμ : ∀ᵐ x ∂μ, -K ≤ x ∧ x ≤ 0) {k m t : ℝ} {u : ℂ} (hu : 0 ≤ u.re) :
    ‖Complex.exp (-(2 * k * u)) * factor μ (-1) k m t u‖
      ≤ exp (-((m + 2 * k) * u.re)) * ‖factor μ (-1) k m t 0‖ := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨hx.1, by linarith [hx.1, hx.2]⟩
  let r : ℝ → ℝ := fun x ↦ t * (-1 * k * (x - m) + (x - m) ^ 2 / 2)
  have hr : Continuous r := by fun_prop
  have e0 : factor μ (-1) k m t 0 = ((∫ x, exp (r x) ∂μ : ℝ) : ℂ) := by
    rw [factor, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [r, zero_mul, zero_add, Complex.ofReal_exp]
  rw [e0, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x ↦ (exp_pos _).le),
    factor, ← integral_const_mul, const_mul_integral]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrable_cont hK (by fun_prop)) (integrable_cont hK (by fun_prop)) ?_)
  filter_upwards [hμ] with x hx
  rw [← Complex.exp_add, Complex.norm_exp, ← exp_add]
  refine exp_le_exp.mpr ?_
  have hre : (-(2 * k * u) + (u * (x - m : ℝ) + (r x : ℝ))).re
      = -((m + 2 * k) * u.re) + r x + x * u.re := by
    rw [show -(2 * (k : ℂ) * u) = ((-(2 * k) : ℝ) : ℂ) * u by push_cast; ring,
      Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_mul_ofReal,
      Complex.ofReal_re]
    ring
  rw [hre]
  linarith [mul_nonpos_of_nonpos_of_nonneg hx.2 hu]

end MMSE.Bounded.Tilt
