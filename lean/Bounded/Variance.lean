import Bounded.Future

/-! The variance of the tilted law changes at a bounded relative rate. This gives the
bounds on the exponential integrals in terms of the weighted integral of the variance. -/

noncomputable section
open MeasureTheory Real Set Filter

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {K b : ℝ} {α α' : ℝ → ℝ}

/-- The variance as the mean of a square. -/
theorem var_eq (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) :
    var μ α t = (∫ x, (x - mean μ α t) ^ 2 * exp (psi α t x) ∂μ) / mom μ α 0 t := by
  have h := integral_centered hK α t 0 1
  simp only [zero_mul, zero_add, one_mul] at h
  exact h.symm

theorem var_nonneg (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) : 0 ≤ var μ α t := by
  rw [var_eq hK]
  exact div_nonneg (integral_nonneg fun x ↦ by positivity) (mom_zero_pos hK α t).le

theorem var_le (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) : var μ α t ≤ K ^ 2 := by
  have h0 := mom_zero_pos hK α t
  have h : mom μ α 2 t ≤ K ^ 2 * mom μ α 0 t := by
    rw [mom, mom, ← integral_const_mul]
    refine integral_mono_ae (integrable_weight hK α 2 t)
      ((integrable_weight hK α 0 t).const_mul _) ?_
    filter_upwards [hK] with x hx
    have h2 : x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    simp only [pow_zero, one_mul]
    gcongr
  have h' := (div_le_iff₀ h0).mpr h
  unfold var
  linarith [sq_nonneg (mean μ α t)]

/-- Derivative of the variance, with its bound. -/
theorem hasDerivAt_var (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) {t A : ℝ} (ht : b < t) (hA : |α' t| ≤ A) :
    ∃ v', HasDerivAt (var μ α) v' t ∧ |v'| ≤ (2 * K * (K + A) + K ^ 2) * var μ α t := by
  have h0 := mom_zero_pos hK α t
  have hm := abs_mean_le hK α t
  have hd (j : ℕ) := hasDerivAt_mom (μ := μ) hK hα hα' j ht
  have hdm : HasDerivAt (mean μ α) _ t := (hd 1).div (hd 0) h0.ne'
  refine ⟨_, ((hd 2).div (hd 0) h0.ne').sub (hdm.pow 2), ?_⟩
  set m := mean μ α t with hmdef
  set β := α' t
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hm
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hv0 := var_nonneg hK α t
  have hvK := var_le hK α t
  -- the third order term
  set Q := (∫ x, ((x - m) ^ 2 * ((x - m) * ((x + m) / 2 + β))) * exp (psi α t x) ∂μ) /
    mom μ α 0 t with hQ
  have hQb : |Q| ≤ 2 * K * (K + A) * var μ α t := by
    rw [hQ, abs_div, abs_of_pos h0, div_le_iff₀ h0, var_eq hK, mul_assoc,
      div_mul_cancel₀ _ h0.ne', ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_cont hK (by have := continuous_psi α t; fun_prop)).abs
      (integrable_cont hK (by have := continuous_psi α t; fun_prop)) ?_)
    filter_upwards [hK] with x hx
    have e1 : |x - m| ≤ 2 * K := by
      rw [abs_le] at hx hm ⊢; constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]
    have e2 : |(x + m) / 2 + β| ≤ K + A := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hA)
      rw [abs_le] at hx hm ⊢; constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x - m)), abs_of_pos (exp_pos _)]
    calc (x - m) ^ 2 * (|x - m| * |(x + m) / 2 + β|) * exp (psi α t x)
        ≤ (x - m) ^ 2 * (2 * K * (K + A)) * exp (psi α t x) := by gcongr
      _ = _ := by ring
  let c : ℕ → ℝ := fun j ↦ match j with
    | 0 => -(m ^ 4 / 2) - β * m ^ 3
    | 1 => 3 * β * m ^ 2 + m ^ 3
    | 2 => -(3 * β * m)
    | 3 => β - m
    | _ => 1 / 2
  have hQm : Q = (∑ j ∈ Finset.range 5, c j * mom μ α j t) / mom μ α 0 t := by
    rw [hQ, ← integral_poly hK α t c 5]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
    ring
  have h1 : mom μ α 1 t = m * mom μ α 0 t := by rw [hmdef, mean, div_mul_cancel₀ _ h0.ne']
  have hval : (fun j ↦ mom μ α j t) 0 = mom μ α 0 t := rfl
  refine le_trans (b := |Q - var μ α t ^ 2 / 2|) (le_of_eq ?_) ?_
  · congr 1
    rw [hQm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, var, ← hmdef, zero_add]
    rw [h1]
    field_simp
    ring
  · calc |Q - var μ α t ^ 2 / 2| ≤ |Q| + |var μ α t ^ 2 / 2| := abs_sub _ _
      _ ≤ 2 * K * (K + A) * var μ α t + K ^ 2 * var μ α t := by
          refine add_le_add hQb ?_
          rw [abs_of_nonneg (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hvK hv0]
      _ = _ := by ring

/-- The variance at the end of a unit interval is at most a constant times its earlier values. -/
theorem var_le_exp_mul (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) {A r h : ℝ} (hr : b < r) (hrh : r ≤ h)
    (hA : ∀ t ∈ Icc r h, |α' t| ≤ A) :
    var μ α h ≤ exp ((2 * K * (K + A) + K ^ 2) * (h - r)) * var μ α r := by
  set C := 2 * K * (K + A) + K ^ 2 with hC
  choose! v' hv' hb using fun t (ht : t ∈ Icc r h) ↦
    hasDerivAt_var (μ := μ) hK hα hα' (hr.trans_le ht.1) (hA t ht)
  have hd (t : ℝ) (ht : t ∈ Icc r h) : HasDerivAt (fun s ↦ exp (-(C * s)) * var μ α s)
      (exp (-(C * t)) * -(C * 1) * var μ α t + exp (-(C * t)) * v' t) t :=
    (((hasDerivAt_id t).const_mul C).neg.exp).mul (hv' t ht)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r h)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht ↦ by
      have h1 := (le_abs_self _).trans (hb t (interior_subset ht))
      nlinarith [exp_pos (-(C * t))])
  have h2 := hanti ⟨le_rfl, hrh⟩ ⟨hrh, le_rfl⟩ hrh
  dsimp only at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (C * h)).le
  rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h3
  rwa [show C * (h - r) = C * h + -(C * r) by ring]

/-- `h` times the variance at `h` is controlled by the weighted integral up to `h`. -/
theorem mul_var_le (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hb : b < 0)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) {A h : ℝ}
    (hh : 2 ≤ h) (hA : ∀ t ∈ Icc 0 h, |α' t| ≤ A) :
    h * var μ α h ≤ 2 * exp (2 * K * (K + A) + K ^ 2) * ∫ t in (0 : ℝ)..h, t * var μ α t := by
  set C := 2 * K * (K + A) + K ^ 2 with hC
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (abs_mean_le hK α h)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 ⟨le_rfl, by linarith⟩)
  have hC0 : 0 ≤ C := by positivity
  have hv (t : ℝ) := var_nonneg hK α t
  have hcont : ContinuousOn (fun t ↦ t * var μ α t) (Icc 0 h) := fun t ht ↦ by
    obtain ⟨v', h1, -⟩ := hasDerivAt_var (μ := μ) hK hα hα' (hb.trans_le ht.1) (hA t ht)
    exact (continuousAt_id.mul h1.continuousAt).continuousWithinAt
  have hi : IntervalIntegrable (fun t ↦ t * var μ α t) volume 0 h :=
    (hcont.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hle : (h - 1) * (exp (-C) * var μ α h) ≤ ∫ t in (0 : ℝ)..h, t * var μ α t := by
    have h1 : ∫ _t in (h - 1)..h, (h - 1) * (exp (-C) * var μ α h)
        ≤ ∫ t in (h - 1)..h, t * var μ α t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hi.mono_set (by
          rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
          exact Icc_subset_Icc (by linarith) le_rfl)) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := by linarith [ht.1]
      refine mul_le_mul ht.1 ?_ (by have := hv h; positivity) ht0
      have h2 := var_le_exp_mul (μ := μ) hK hα hα' (hb.trans_le ht0) ht.2
        fun s hs ↦ hA s ⟨ht0.trans hs.1, hs.2⟩
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      refine h2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hv t))
      rw [← hC]
      nlinarith [ht.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul] at h1
    refine h1.trans (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      ?_ hi)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    exact mul_nonneg ht.1.le (hv t)
  have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * exp C)
  refine le_trans ?_ h3
  have e : 2 * exp C * ((h - 1) * (exp (-C) * var μ α h))
      = 2 * (h - 1) * var μ α h * (exp C * exp (-C)) := by ring
  rw [e, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  nlinarith [hv h]

end MMSE.Bounded.Tilt
