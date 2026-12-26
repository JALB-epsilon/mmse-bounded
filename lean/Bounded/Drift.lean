import Bounded.BalancePoint

/-! Changes of the conditional means and of the balance point are controlled by the integral
of the variances. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- A function whose derivative is controlled by `c v` changes by at most `c ∫ v`. -/
theorem abs_sub_le_integral {f v : ℝ → ℝ} {b s t c : ℝ} (hb : b < s) (hst : s ≤ t)
    (hv : ContinuousOn v (Ioi b))
    (hf : ∀ x ∈ Icc s t, ∃ f', HasDerivAt f f' x ∧ |f'| ≤ c * v x) :
    |f t - f s| ≤ c * ∫ x in s..t, v x := by
  have hV (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt (fun y ↦ ∫ x in s..y, v x) (v x) x := by
    have hxb : b < x := hb.trans_le hx.1
    have hcx : ContinuousAt v x := hv.continuousAt (Ioi_mem_nhds hxb)
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcx
    · refine (hv.mono fun y hy ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hx.1] at hy
      exact hb.trans_le hy.1
    · exact hv.stronglyMeasurableAtFilter isOpen_Ioi x hxb
  choose! f' hf' hb' using hf
  have h1 : MonotoneOn (fun y ↦ (c * ∫ x in s..y, v x) - f y) (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (f' := fun y ↦ c * v y - f' y) (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact (((hV x hx).const_mul c).sub (hf' x hx)).continuousAt.continuousWithinAt
    · have hx' := interior_subset hx
      exact (((hV x hx').const_mul c).sub (hf' x hx')).hasDerivWithinAt
    · linarith [(abs_le.mp (hb' x (interior_subset hx))).2]
  have h2 : MonotoneOn (fun y ↦ (c * ∫ x in s..y, v x) + f y) (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (f' := fun y ↦ c * v y + f' y) (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact (((hV x hx).const_mul c).add (hf' x hx)).continuousAt.continuousWithinAt
    · have hx' := interior_subset hx
      exact (((hV x hx').const_mul c).add (hf' x hx')).hasDerivWithinAt
    · linarith [(abs_le.mp (hb' x (interior_subset hx))).1]
  have h3 := h1 ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have h4 := h2 ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [intervalIntegral.integral_same, mul_zero] at h3 h4
  rw [abs_le]
  constructor <;> linarith

variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {K b : ℝ} {α α' : ℝ → ℝ}

/-- The derivative of the mean. -/
theorem hasDerivAt_mean_abs (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) {t A : ℝ} (ht : b < t) (hA : |α' t| ≤ A) :
    ∃ m', HasDerivAt (mean μ α) m' t ∧ |m'| ≤ (K + A) * var μ α t := by
  have h0 := mom_zero_pos hK α t
  have hm := abs_mean_le hK α t
  have hd := (hasDerivAt_mom (μ := μ) hK hα hα' 1 ht).div
    (hasDerivAt_mom (μ := μ) hK hα hα' 0 ht) h0.ne'
  refine ⟨_, hd, ?_⟩
  set m := mean μ α t with hmdef
  set β := α' t
  have hm1 : mom μ α 1 t = m * mom μ α 0 t := by rw [hmdef, mean]; field_simp
  let c : ℕ → ℝ := fun j ↦ match j with
    | 0 => m ^ 3 / 2 + β * m ^ 2
    | 1 => -(m ^ 2 / 2) - 2 * m * β
    | 2 => β - m / 2
    | _ => 1 / 2
  have hpoly : ∫ x, ((x - m) ^ 2 * ((x + m) / 2 + β)) * exp (psi α t x) ∂μ =
      ∑ j ∈ Finset.range 4, c j * mom μ α j t := by
    rw [← integral_poly hK α t c 4]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
    ring
  have hexpr : (mom μ α (1 + 2) t / 2 + β * mom μ α (1 + 1) t) * mom μ α 0 t -
      mom μ α 1 t * (mom μ α (0 + 2) t / 2 + β * mom μ α (0 + 1) t) =
      (∫ x, ((x - m) ^ 2 * ((x + m) / 2 + β)) * exp (psi α t x) ∂μ) * mom μ α 0 t := by
    rw [hpoly]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, hm1]
    ring
  have cψ := continuous_psi α t
  have i1 : Integrable (fun x ↦ (x - m) ^ 2 * exp (psi α t x)) μ :=
    integrable_cont hK (by fun_prop)
  have hbound : |∫ x, ((x - m) ^ 2 * ((x + m) / 2 + β)) * exp (psi α t x) ∂μ| ≤
      (K + A) * ∫ x, (x - m) ^ 2 * exp (psi α t x) ∂μ := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_cont hK (by fun_prop)).abs (i1.const_mul _) ?_)
    filter_upwards [hK] with x hx
    have hxm : |(x + m) / 2| ≤ K := by
      rw [abs_le] at hx hm ⊢; constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (exp_pos _)]
    calc _ ≤ (x - m) ^ 2 * (K + A) * exp (psi α t x) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add hxm hA)
      _ = _ := by ring
  rw [hexpr, var_eq hK, ← hmdef, abs_div, abs_mul, abs_of_pos h0, abs_of_pos (pow_pos h0 2),
    div_le_iff₀ (pow_pos h0 2)]
  calc _ ≤ ((K + A) * ∫ x, (x - m) ^ 2 * exp (psi α t x) ∂μ) * mom μ α 0 t :=
        mul_le_mul_of_nonneg_right hbound h0.le
    _ = _ := by field_simp

/-- The variance at a time, from its integral over the previous unit of time. -/
theorem var_le_integral (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) {T A : ℝ} (hT : b < T - 1)
    (hA : ∀ t ∈ Icc (T - 1) T, |α' t| ≤ A) :
    var μ α T ≤ exp (2 * K * (K + A) + K ^ 2) * ∫ t in (T - 1)..T, var μ α t := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (abs_mean_le (μ := μ) hK α T)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA T ⟨by linarith, le_rfl⟩)
  have hcv : ContinuousOn (var μ α) (Ioi b) := fun t ht ↦ by
    obtain ⟨v', h1, -⟩ := hasDerivAt_var (μ := μ) hK hα hα' ht le_rfl
    exact h1.continuousAt.continuousWithinAt
  have h1 : ∫ _t in (T - 1)..T, var μ α T ≤
      ∫ t in (T - 1)..T, exp (2 * K * (K + A) + K ^ 2) * var μ α t := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hcv.mono fun t ht ↦ ?_).intervalIntegrable.const_mul _) fun t ht ↦ ?_
    · rw [uIcc_of_le (by linarith)] at ht
      exact hT.trans_le ht.1
    · refine (var_le_exp_mul (μ := μ) hK hα hα' (hT.trans_le ht.1) ht.2 fun s hs ↦
        hA s ⟨ht.1.trans hs.1, hs.2⟩).trans ?_
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (var_nonneg hK α t)
      exact mul_le_of_le_one_right (by positivity) (by linarith [ht.1])
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h1
  simpa using h1

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {a a' : ℝ → ℝ}

/-- The velocity of the balance point. -/
theorem abs_velocity (h : Balance p n K b a a') {T : ℝ} (hT : b < T)
    (hd : K ≤ mean p a T - mean n a T) :
    |a' T + (mean p a T + mean n a T) / 2| ≤ 1 / (2 * K) * (var p a T + var n a T) := by
  have hK := h.pos
  have p0 := mom_zero_pos h.abs_right a T
  have e0 := h.equal T hT
  have e1 : mom n a 2 T / 2 + a' T * mom n a 1 T = mom p a 2 T / 2 + a' T * mom p a 1 T := by
    have d1 := hasDerivAt_mom (μ := n) h.abs_left h.shift h.cont 0 hT
    have d2 := hasDerivAt_mom (μ := p) h.abs_right h.shift h.cont 0 hT
    refine d1.unique (d2.congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hT] with s hs using h.equal s hs
  have v1 := var_nonneg h.abs_right a T
  have v2 := var_nonneg h.abs_left a T
  have p2 : mom p a 2 T = (var p a T + mean p a T ^ 2) * mom p a 0 T := by
    rw [var]; field_simp; ring
  have p1 : mom p a 1 T = mean p a T * mom p a 0 T := by rw [mean]; field_simp
  have n2 : mom n a 2 T = (var n a T + mean n a T ^ 2) * mom p a 0 T := by
    rw [var, ← e0]
    have n0 := (mom_zero_pos h.abs_left a T).ne'
    field_simp; ring
  have n1 : mom n a 1 T = mean n a T * mom p a 0 T := by
    rw [mean, ← e0]
    have n0 := (mom_zero_pos h.abs_left a T).ne'
    field_simp
  rw [p1, p2, n1, n2] at e1
  generalize mean p a T = m at *
  generalize mean n a T = m' at *
  generalize var p a T = v at *
  generalize var n a T = v' at *
  have e2 : (a' T + (m + m') / 2) * (m - m') = (v' - v) / 2 := by
    refine mul_right_cancel₀ p0.ne' ?_
    linarith
  have hpos : 0 < m - m' := by linarith
  have e3 : |a' T + (m + m') / 2| * (m - m') ≤ (v + v') / 2 := by
    have e5 : |a' T + (m + m') / 2| * (m - m') = |(v' - v) / 2| := by
      rw [← e2, abs_mul, abs_of_pos hpos]
    rw [e5, abs_le]
    constructor <;> linarith
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have e4 : |a' T + (m + m') / 2| * K ≤ |a' T + (m + m') / 2| * (m - m') :=
    mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  linarith

end Balance

end MMSE.Bounded.Tilt
