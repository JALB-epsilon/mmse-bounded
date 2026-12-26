import Bounded.PointBalance
import Bounded.Near

/-! The variances on a window of fixed length are comparable, and they tend to zero. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- The variance at an earlier time, from a later one. -/
theorem var_le_exp_mul_back {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {K b : ℝ}
    {α α' : ℝ → ℝ} (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) {A r h : ℝ} (hr : b < r) (hrh : r ≤ h)
    (hA : ∀ t ∈ Icc r h, |α' t| ≤ A) :
    var μ α r ≤ exp ((2 * K * (K + A) + K ^ 2) * (h - r)) * var μ α h := by
  set C := 2 * K * (K + A) + K ^ 2 with hC
  choose! v' hv' hb using fun t (ht : t ∈ Icc r h) ↦
    hasDerivAt_var (μ := μ) hK hα hα' (hr.trans_le ht.1) (hA t ht)
  have hd (t : ℝ) (ht : t ∈ Icc r h) : HasDerivAt (fun t ↦ exp (C * t) * var μ α t)
      (exp (C * t) * (C * 1) * var μ α t + exp (C * t) * v' t) t :=
    ((hasDerivAt_id t).const_mul C).exp.mul (hv' t ht)
  have hm : MonotoneOn (fun t ↦ exp (C * t) * var μ α t) (Icc r h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r h)
      (f' := fun t ↦ exp (C * t) * (C * 1) * var μ α t + exp (C * t) * v' t)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have h1 := (abs_le.mp (hb t (interior_subset ht))).1
    have h2 : exp (C * t) * (C * 1) * var μ α t + exp (C * t) * v' t =
        exp (C * t) * (C * var μ α t + v' t) := by ring
    dsimp only
    rw [h2]
    exact mul_nonneg (exp_pos _).le (by linarith)
  have h1 := hm ⟨le_rfl, hrh⟩ ⟨hrh, le_rfl⟩ hrh
  dsimp only at h1
  have e1 : exp (C * (h - r)) * var μ α h = exp (-(C * r)) * (exp (C * h) * var μ α h) := by
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  have e2 : var μ α r = exp (-(C * r)) * (exp (C * r) * var μ α r) := by
    rw [← mul_assoc, ← exp_add]; simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- The variances on a window are at most a multiple of the variance at an inner time. -/
theorem spread_window (h : Balance p n K b a a') {T q s : ℝ} (hq : 0 ≤ q) (hT : b < T - q)
    (hA : ∀ t ∈ Icc (T - q) (T + q), |a' t| ≤ K / 8) (hs : s ∈ Icc (T - q) (T + q)) :
    spread p n a s ≤ exp ((2 * K * (K + K / 8) + K ^ 2) * q) * spread p n a T := by
  have hK := h.pos
  have hC : 0 ≤ 2 * K * (K + K / 8) + K ^ 2 := by positivity
  have key {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ K) :
      var μ a s ≤ exp ((2 * K * (K + K / 8) + K ^ 2) * q) * var μ a T := by
    have h0 := var_nonneg hμ a T
    rcases le_total s T with h1 | h1
    · refine (var_le_exp_mul_back (μ := μ) hμ h.shift h.cont (hT.trans_le hs.1) h1 fun t ht ↦
        hA t ⟨hs.1.trans ht.1, by linarith [ht.2]⟩).trans ?_
      gcongr; linarith [hs.1]
    · refine (var_le_exp_mul (μ := μ) hμ h.shift h.cont (by linarith) h1 fun t ht ↦
        hA t ⟨by linarith [ht.1], ht.2.trans hs.2⟩).trans ?_
      gcongr; linarith [hs.2]
  rw [spread, spread, mul_add]
  exact add_le_add (key h.abs_right) (key h.abs_left)

theorem window_le_spread (h : Balance p n K b a a') {T q : ℝ} (hq : 1 ≤ q) (hT : b < T - 2 * q)
    (hA : ∀ t ∈ Icc (T - 2 * q) (T + 2 * q), |a' t| ≤ K / 8) :
    ∫ s in (T - q - 1)..(T + q), spread p n a s ≤
      3 * q * exp ((2 * K * (K + K / 8) + K ^ 2) * (2 * q)) * spread p n a T := by
  set E := exp ((2 * K * (K + K / 8) + K ^ 2) * (2 * q))
  have h0 := h.spread_nonneg T
  have hi : IntervalIntegrable (spread p n a) volume (T - q - 1) (T + q) :=
    (h.continuousOn_spread.mono fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      have := ht.1
      exact show b < t by linarith).intervalIntegrable
  calc _ ≤ ∫ _s in (T - q - 1)..(T + q), E * spread p n a T := by
        refine intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
          fun s hs ↦ h.spread_window (by linarith) hT hA ⟨by linarith [hs.1], by linarith [hs.2]⟩
    _ = (2 * q + 1) * (E * spread p n a T) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 3 * q * (E * spread p n a T) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (exp_pos _).le h0)
    _ = _ := by ring

/-- The variances tend to zero. -/
theorem tendsto_spread (h : Balance p n K b a a') : Tendsto (spread p n a) atTop (𝓝 0) := by
  have := neZero_neg n
  have key {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {β : ℝ → ℝ}
      (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K) (hm : Tendsto (mean μ β) atTop (𝓝 K)) :
      Tendsto (var μ β) atTop (𝓝 0) := by
    have hK : ∀ᵐ x ∂μ, |x| ≤ K :=
      hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
    have h1 : Tendsto (fun T ↦ K ^ 2 - mean μ β T ^ 2) atTop (𝓝 0) := by
      have := (hm.pow 2).const_sub (K ^ 2)
      rwa [sub_self] at this
    exact squeeze_zero (var_nonneg hK β) (fun T ↦ by
      rw [var]; linarith [(second_moment hμ β T).2]) h1
  have h2 := key h.reflect.right h.reflect.mean_right
  have h3 := (key h.right h.mean_right).add h2
  rw [add_zero] at h3
  exact h3.congr fun T ↦ by rw [spread, var_reflect]

end Balance

end MMSE.Bounded.Tilt
