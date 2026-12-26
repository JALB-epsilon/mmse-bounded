import Bounded.Transport
import Bounded.ExpInt
import Mathlib.Analysis.Complex.TaylorSeries

/-! The transform of a law on an interval satisfies the assumptions of the transport theorem. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded

theorem Heat.const_mul' {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} {I U : Set ℂ} (h : Heat g a a₀ I U) (c : ℂ) :
    Heat (fun t z ↦ c * g t z) a a₀ I U := by
  refine ⟨⟨continuousOn_const.mul h.joint.cont, fun z hz ↦ (h.joint.time z hz).const_mul c,
    fun t ht ↦ (h.joint.space t ht).const_mul c⟩, fun t ht z hz ↦ ?_⟩
  have h1 (w : ℂ) : deriv (fun z ↦ c * g t z) w = c * deriv (g t) w := deriv_const_mul_field c
  rw [deriv_const_mul_field, h.eq t ht z hz, h1, funext h1, deriv_const_mul_field]
  ring

/-- A solution that vanishes at one time has no time derivatives there. -/
theorem Heat.iteratedDeriv_time {s₀ : ℂ} (k : ℕ) : ∀ {g : ℂ → ℂ → ℂ}, Heat g 0 0 univ univ →
    (∀ z, g s₀ z = 0) → ∀ z, iteratedDeriv k (fun t ↦ g t z) s₀ = 0 := by
  induction k with
  | zero => exact fun _ h z ↦ by simpa using h z
  | succ k ih =>
    intro g hg h z
    have h1 : deriv (fun t ↦ g t z) = fun t ↦ (1 / 2) * iteratedDeriv 2 (g t) z := by
      funext t
      rw [hg.eq t (mem_univ _) z (mem_univ _), iteratedDeriv_succ, iteratedDeriv_one]
      ring
    rw [iteratedDeriv_succ', h1]
    refine ih ((hg.iterate isOpen_univ isOpen_univ 2).const_mul' (1 / 2)) (fun w ↦ ?_) z
    have h2 : g s₀ = fun _ ↦ 0 := funext h
    rw [h2]
    simp

theorem Heat.eq_zero {g : ℂ → ℂ → ℂ} (hg : Heat g 0 0 univ univ) {s₀ : ℂ}
    (h : ∀ z, g s₀ z = 0) (t z : ℂ) : g t z = 0 := by
  have hd : Differentiable ℂ fun t ↦ g t z := differentiableOn_univ.mp
    (hg.joint.time z (mem_univ _))
  rw [← Complex.taylorSeries_eq_of_entire' s₀ t hd]
  simp [hg.iteratedDeriv_time _ h z]

namespace Tilt

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] [NeZero ρ] {K : ℝ}

set_option backward.isDefEq.respectTransparency false in
theorem cheat_zero_zero (ρ : Measure ℝ) : cheat ρ 0 0 = (ρ.real univ : ℂ) := by
  unfold cheat expInt
  simp only [zero_mul, add_zero, Complex.exp_zero, mul_one, integral_const]
  rw [Complex.real_smul, mul_one]

theorem real_univ_pos (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NeZero ρ] : 0 < ρ.real univ :=
  measureReal_univ_pos

theorem cheat_ne (hK : ∀ᵐ x ∂ρ, |x| ≤ K) (s : ℂ) : ∃ z, cheat ρ s z ≠ 0 := by
  by_contra! h
  have h1 := (heat_cheat hK).eq_zero h 0 0
  rw [cheat_zero_zero, Complex.ofReal_eq_zero] at h1
  exact (real_univ_pos ρ).ne' h1

omit [NeZero ρ] in
theorem norm_cheat_le (hK : ∀ᵐ x ∂ρ, |x| ≤ K) (t z : ℂ) :
    ‖cheat ρ t z‖ ≤ exp (‖t‖ * (K ^ 2 / 2) + ‖z‖ * K) * ρ.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := ρ)
    (f := fun x : ℝ ↦ (1 : ℂ) * Complex.exp (t * ((0 * x + x ^ 2 / 2 : ℝ) : ℂ) + z * x))
    (C := exp (‖t‖ * (K ^ 2 / 2) + ‖z‖ * K)) (hK.mono fun x hx ↦ ?_)
  · exact h
  have hK0 : 0 ≤ K := (abs_nonneg x).trans hx
  have := norm_term_le (a := fun _ ↦ (1 : ℂ)) (p := fun x ↦ 0 * x + x ^ 2 / 2) (q := fun x ↦ x)
    (A := 1) (P := K ^ 2 / 2) (Q := K) (x := x) (t := t) (z := z) zero_le_one le_rfl le_rfl
    ⟨by simp, ?_, hx⟩
  · simpa using this
  · dsimp only
    rw [zero_mul, zero_add, abs_of_nonneg (by positivity)]
    have := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
    linarith

set_option backward.isDefEq.respectTransparency false in
omit [NeZero ρ] in
/-- The value at the origin stays away from zero for small imaginary times. -/
theorem le_norm_cheat (hK : ∀ᵐ x ∂ρ, |x| ≤ K) {t σ : ℝ} (hσ : |σ| * K ^ 2 ≤ 2) :
    exp (-(|t| * (K ^ 2 / 2))) / 2 * ρ.real univ ≤ ‖cheat ρ (t + σ * Complex.I) 0‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have hi : Integrable (fun x : ℝ ↦ (1 : ℂ) *
      Complex.exp ((t + σ * Complex.I) * ((0 * x + x ^ 2 / 2 : ℝ) : ℂ) + 0 * x)) ρ :=
    integrable_term (μ := ρ) hK (a := fun _ ↦ 1) (p := fun x ↦ 0 * x + x ^ 2 / 2)
      (q := fun x ↦ x) continuous_const (by fun_prop) continuous_id (t + σ * Complex.I) 0
  have h1 : (cheat ρ (t + σ * Complex.I) 0).re = ∫ x, exp (t * (x ^ 2 / 2)) *
      cos (σ * (x ^ 2 / 2)) ∂ρ := by
    unfold cheat expInt
    refine (integral_re hi).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.re_eq_complex_re, one_mul, Complex.exp_re]
    have e : ((t : ℂ) + σ * Complex.I) * ((0 * x + x ^ 2 / 2 : ℝ) : ℂ) + 0 * x =
        ((t * (x ^ 2 / 2) : ℝ) : ℂ) + ((σ * (x ^ 2 / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_add,
      mul_one]
  have hre : Integrable (fun x ↦ exp (t * (x ^ 2 / 2)) * cos (σ * (x ^ 2 / 2))) ρ := by
    refine Integrable.of_bound (by fun_prop) (exp (|t| * (K ^ 2 / 2))) (hK.mono fun x hx ↦ ?_)
    have h2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans (exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  rw [h1]
  have h3 : exp (-(|t| * (K ^ 2 / 2))) / 2 * ρ.real univ =
      ∫ _, exp (-(|t| * (K ^ 2 / 2))) / 2 ∂ρ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [h3]
  refine integral_mono_ae (integrable_const _) hre (hK.mono fun x hx ↦ ?_)
  have h2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
  have h4 : |σ * (x ^ 2 / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)]
    nlinarith [abs_nonneg σ]
  have h5 : 1 / 2 ≤ cos (σ * (x ^ 2 / 2)) := by
    have h6 := Real.one_sub_sq_div_two_le_cos (x := σ * (x ^ 2 / 2))
    have h7 : (σ * (x ^ 2 / 2)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h4
    linarith
  have h6 : exp (-(|t| * (K ^ 2 / 2))) ≤ exp (t * (x ^ 2 / 2)) := by
    refine exp_le_exp.mpr ?_
    have h7 := neg_abs_le t
    nlinarith [abs_nonneg t, sq_nonneg x]
  calc exp (-(|t| * (K ^ 2 / 2))) / 2 = exp (-(|t| * (K ^ 2 / 2))) * (1 / 2) := by ring
    _ ≤ exp (t * (x ^ 2 / 2)) * cos (σ * (x ^ 2 / 2)) := by gcongr

/-- The transform of a nonzero finite law on an interval. -/
theorem flow_cheat (hK : ∀ᵐ x ∂ρ, |x| ≤ K) (hK0 : 0 < K) : Flow (cheat ρ) := by
  refine ⟨heat_cheat hK, cheat_ne hK, fun T₀ T₁ ↦ ?_⟩
  set m := ρ.real univ with hm
  have hm0 : 0 < m := real_univ_pos ρ
  set M := max |T₀| |T₁| + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨1 + m + M * (K ^ 2 / 2) + 32 * K + |log (m / 2)|, ?_, ?_⟩
  · have : 0 ≤ M * (K ^ 2 / 2) := by positivity
    linarith [abs_nonneg (log (m / 2))]
  have h1 : ∀ᶠ σ : ℝ in 𝓝 0, |σ| * K ^ 2 < 2 := by
    have : Continuous fun σ : ℝ ↦ |σ| * K ^ 2 := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ σ : ℝ in 𝓝 0, |σ| < 1 :=
    (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simp))
  filter_upwards [h1, h2] with σ hσ1 hσ2
  refine ⟨(heat_cheat hK).time_shift _, fun t ht R hR ↦ ⟨?_, fun z hz ↦ ?_, 0, ?_, ?_⟩⟩
  · exact ((heat_cheat hK).joint.space _ (mem_univ _)).mono (subset_univ _)
  · have htM : |t| ≤ max |T₀| |T₁| := abs_le_max_abs_abs ht.1 ht.2
    have h3 : ‖(t : ℂ) + σ * Complex.I‖ ≤ M := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    have h4 : ‖z‖ ≤ 32 * R := (mem_ball_zero_iff.mp hz).le
    have h5 : m ≤ exp m := by linarith [add_one_le_exp m]
    refine (norm_cheat_le hK _ _).trans ?_
    calc exp (‖(t : ℂ) + σ * Complex.I‖ * (K ^ 2 / 2) + ‖z‖ * K) * ρ.real univ
        ≤ exp (M * (K ^ 2 / 2) + 32 * R * K) * exp m := by gcongr
      _ = exp (M * (K ^ 2 / 2) + 32 * R * K + m) := (exp_add _ _).symm
      _ ≤ _ := by
        refine exp_le_exp.mpr ?_
        have h6 : 0 ≤ M * (K ^ 2 / 2) := by positivity
        have h7 := abs_nonneg (log (m / 2))
        nlinarith
  · exact mem_closedBall_self (by linarith)
  · have htM : |t| ≤ M := by
      have : |t| ≤ max |T₀| |T₁| := abs_le_max_abs_abs ht.1 ht.2
      linarith
    refine le_trans ?_ (le_norm_cheat hK (t := t) hσ1.le)
    have h3 : exp (-(|t| * (K ^ 2 / 2))) / 2 * m = exp (-(|t| * (K ^ 2 / 2)) + log (m / 2)) := by
      rw [exp_add, exp_log (by positivity)]
      ring
    rw [← hm, h3]
    refine exp_le_exp.mpr ?_
    have h6 : 0 ≤ M * (K ^ 2 / 2) := by positivity
    have h7 := neg_abs_le (log (m / 2))
    have h8 := abs_nonneg (log (m / 2))
    have h9 : |t| * (K ^ 2 / 2) ≤ M * (K ^ 2 / 2) := by gcongr
    nlinarith

end Tilt

end MMSE.Bounded
