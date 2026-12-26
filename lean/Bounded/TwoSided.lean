import Bounded.BalancePoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Size of one factor when time is available on both sides. The two exponential moments
control the factor through `e ^ x - 1 - x ≤ 2 (cosh x - 1)`, without a separate case for
small cost. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} {K : ℝ}

theorem norm_exp_sub_le (w : ℂ) {y : ℝ} (h : ‖w‖ ≤ |y|) :
    ‖Complex.exp w - 1 - w‖ ≤ exp y + exp (-y) - 2 := by
  have h1 : ‖Complex.exp w - 1 - w‖ ≤ exp ‖w‖ - 1 - ‖w‖ := by
    have := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at this
    rw [sub_sub, sub_sub]
    exact this
  have h2 : 1 - ‖w‖ ≤ exp (-‖w‖) := by linarith [add_one_le_exp (-‖w‖)]
  have h3 : exp ‖w‖ + exp (-‖w‖) ≤ exp y + exp (-y) := by
    have := cosh_le_cosh.mpr (show |‖w‖| ≤ |y| by rwa [abs_of_nonneg (norm_nonneg w)])
    rw [cosh_eq, cosh_eq] at this
    linarith
  linarith

variable [IsProbabilityMeasure μ]

/-- Upper bound for a factor from its two exponential moments. -/
theorem norm_factor_two_sided (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K) {k m κ h w Y t : ℝ} {u : ℂ}
    (hκ : 0 < κ) (hκ' : κ ≤ k - m / 2) (h1 : ∫ x, (x - m) ∂μ = 0)
    (h2 : ∫ x, (x - m) ^ 2 ∂μ = w)
    (hp : ∫ x, exp (h * (k * (x - m) + (x - m) ^ 2 / 2)) ∂μ ≤ exp Y)
    (hn : ∫ x, exp (-h * (k * (x - m) + (x - m) ^ 2 / 2)) ∂μ ≤ exp Y)
    (hu : ‖u‖ + κ * |t| ≤ κ * h) :
    ‖factor μ 1 k m t u‖ ≤ exp (|t| * w / 2 + 2 * Y) := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  let V : ℝ → ℝ := fun x ↦ k * (x - m) + (x - m) ^ 2 / 2
  let W : ℝ → ℂ := fun x ↦ u * (x - m : ℝ) + (t * V x : ℝ)
  have hcV : Continuous V := by fun_prop
  have hcW : Continuous W := by fun_prop
  have i1 : Integrable (fun x ↦ x - m) μ := integrable_cont hK (by fun_prop)
  have i2 : Integrable (fun x ↦ (x - m) ^ 2) μ := integrable_cont hK (by fun_prop)
  have iV : Integrable V μ := integrable_cont hK hcV
  have ip : Integrable (fun x ↦ exp (h * V x)) μ := integrable_cont hK (by fun_prop)
  have im : Integrable (fun x ↦ exp (-h * V x)) μ := integrable_cont hK (by fun_prop)
  have hV : ∫ x, V x ∂μ = w / 2 := by
    change ∫ x, (k * (x - m) + (x - m) ^ 2 / 2) ∂μ = _
    rw [integral_add (i1.const_mul k) (i2.div_const 2), integral_const_mul, integral_div, h1, h2]
    ring
  have iu : Integrable (fun x ↦ u * ((x - m : ℝ) : ℂ)) μ := i1.ofReal.const_mul u
  have it : Integrable (fun x ↦ ((t * V x : ℝ) : ℂ)) μ := (iV.const_mul t).ofReal
  have iW : Integrable W μ := iu.add it
  have hW : ∫ x, W x ∂μ = ((t * w / 2 : ℝ) : ℂ) := by
    change ∫ x, (u * ((x - m : ℝ) : ℂ) + ((t * V x : ℝ) : ℂ)) ∂μ = _
    have e1 : ∫ x, ((x - m : ℝ) : ℂ) ∂μ = ((∫ x, (x - m) ∂μ : ℝ) : ℂ) :=
      integral_complex_ofReal
    have e2 : ∫ x, ((t * V x : ℝ) : ℂ) ∂μ = ((∫ x, t * V x ∂μ : ℝ) : ℂ) :=
      integral_complex_ofReal
    rw [integral_add iu it, ← const_mul_integral, e1, e2, h1, integral_const_mul, hV]
    push_cast
    ring
  have hdom : ∀ᵐ x ∂μ, ‖Complex.exp (W x) - 1 - W x‖ ≤
      exp (h * V x) + exp (-h * V x) - 2 := by
    filter_upwards [hμ] with x hx
    rw [neg_mul]
    refine norm_exp_sub_le _ ?_
    have e1 : V x = (x - m) * (k + (x - m) / 2) := by simp only [V]; ring
    have e2 : κ ≤ k + (x - m) / 2 := by linarith [hx.1]
    have e3 : κ * |x - m| ≤ |V x| := by
      rw [e1, abs_mul, abs_of_pos (hκ.trans_le e2), mul_comm]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    have e4 : ‖W x‖ ≤ ‖u‖ * |x - m| + |t| * |V x| := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul]
    have hh : 0 ≤ h := by
      have : 0 ≤ κ * h := le_trans (by positivity) hu
      exact nonneg_of_mul_nonneg_right this hκ
    rw [abs_mul, abs_of_nonneg hh]
    refine e4.trans ?_
    have e5 : ‖u‖ * (κ * |x - m|) ≤ ‖u‖ * |V x| := mul_le_mul_of_nonneg_left e3 (norm_nonneg u)
    have e6 : (‖u‖ + κ * |t|) * |V x| ≤ κ * h * |V x| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    refine le_of_mul_le_mul_left ?_ hκ
    linarith
  have hw : 0 ≤ w := by rw [← h2]; exact integral_nonneg fun x ↦ sq_nonneg _
  have iE : Integrable (fun x ↦ Complex.exp (W x)) μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (f := fun x ↦ Complex.exp (W x)) (by fun_prop)
    refine Integrable.of_bound (by fun_prop) C ?_
    filter_upwards [hK] with x hx using hC x (abs_le.mp hx)
  have hsplit : factor μ 1 k m t u = (∫ x, (Complex.exp (W x) - 1 - W x) ∂μ) +
      (1 + ((t * w / 2 : ℝ) : ℂ)) := by
    have e1 : factor μ 1 k m t u = ∫ x, Complex.exp (W x) ∂μ := by
      unfold factor; simp only [W, V, one_mul]
    have i3 : Integrable (fun x ↦ Complex.exp (W x) - 1) μ := iE.sub (integrable_const _)
    rw [integral_sub i3 iW, integral_sub iE (integrable_const _), hW, e1]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hrem : ‖∫ x, (Complex.exp (W x) - 1 - W x) ∂μ‖ ≤ 2 * (exp Y - 1) := by
    have i4 : Integrable (fun x ↦ exp (h * V x) + exp (-h * V x)) μ := ip.add im
    have i5 : Integrable (fun x ↦ exp (h * V x) + exp (-h * V x) - 2) μ :=
      i4.sub (integrable_const 2)
    refine (norm_integral_le_of_norm_le i5 hdom).trans ?_
    have e1 : ∫ x, (exp (h * V x) + exp (-h * V x) - 2) ∂μ =
        ∫ x, exp (h * V x) ∂μ + ∫ x, exp (-h * V x) ∂μ - 2 := by
      rw [integral_sub i4 (integrable_const 2), integral_add ip im]
      simp
    rw [e1]
    linarith
  have hlin : ‖(1 : ℂ) + ((t * w / 2 : ℝ) : ℂ)‖ ≤ 1 + |t| * w / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hw,
      abs_two]
  have hx : 0 ≤ |t| * w / 2 := by positivity
  have hY : 0 ≤ exp Y - 1 := by linarith [norm_nonneg (∫ x, (Complex.exp (W x) - 1 - W x) ∂μ)]
  rw [hsplit, exp_add, two_mul, exp_add]
  refine (norm_add_le _ _).trans ?_
  have e1 := add_one_le_exp (|t| * w / 2)
  have e2 : (1 + |t| * w / 2) * (1 + 2 * (exp Y - 1)) ≤
      exp (|t| * w / 2) * (exp Y * exp Y) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (exp_pos _).le
  nlinarith [mul_nonneg hx hY]

/-- Lower bound for a factor at the origin. -/
theorem le_factor_zero (hK : ∀ᵐ x ∂μ, |x| ≤ K) {k m w : ℝ} (t : ℝ)
    (h1 : ∫ x, (x - m) ∂μ = 0) (h2 : ∫ x, (x - m) ^ 2 ∂μ = w) :
    exp (-(|t| * w / 2)) ≤ ‖factor μ 1 k m t 0‖ := by
  let V : ℝ → ℝ := fun x ↦ k * (x - m) + (x - m) ^ 2 / 2
  have hcV : Continuous V := by fun_prop
  have i1 : Integrable (fun x ↦ x - m) μ := integrable_cont hK (by fun_prop)
  have i2 : Integrable (fun x ↦ (x - m) ^ 2) μ := integrable_cont hK (by fun_prop)
  have iV : Integrable V μ := integrable_cont hK hcV
  have hV : ∫ x, V x ∂μ = w / 2 := by
    change ∫ x, (k * (x - m) + (x - m) ^ 2 / 2) ∂μ = _
    rw [integral_add (i1.const_mul k) (i2.div_const 2), integral_const_mul, integral_div, h1, h2]
    ring
  have hw : 0 ≤ w := by rw [← h2]; exact integral_nonneg fun x ↦ sq_nonneg _
  have e1 : factor μ 1 k m t 0 = ((∫ x, exp (t * V x) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [zero_mul, zero_add, one_mul, Complex.ofReal_exp]
  set c := t * w / 2 with hc
  have i3 : Integrable (fun x ↦ t * V x - c) μ := (iV.const_mul t).sub (integrable_const c)
  have i4 : Integrable (fun x ↦ exp c * (t * V x - c + 1)) μ :=
    (i3.add (integrable_const 1)).const_mul _
  have e2 : exp c ≤ ∫ x, exp (t * V x) ∂μ := by
    have e3 : ∫ x, exp c * (t * V x - c + 1) ∂μ = exp c := by
      rw [integral_const_mul, integral_add i3 (integrable_const 1),
        integral_sub (iV.const_mul t) (integrable_const c), integral_const_mul, hV]
      simp only [integral_const, probReal_univ, one_smul]
      rw [hc]; ring
    rw [← e3]
    refine integral_mono i4 (integrable_cont hK (by fun_prop)) fun x ↦ ?_
    dsimp only
    calc exp c * (t * V x - c + 1) ≤ exp c * exp (t * V x - c) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos c).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (exp_le_exp.mpr ?_) (e2.trans (le_abs_self _))
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le t) hw]

end MMSE.Bounded.Tilt
