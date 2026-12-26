import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The choice of light passages in the proof that every zero has a fixed index.

A passage goes from distance `2 ^ n` to distance `2 ^ (n + 1)`. The costs of the
passages have a finite sum, so infinitely many of them are light enough for the
estimates with the factor `log R * log (log R)`. -/

noncomputable section
open Filter Finset MeasureTheory Set

namespace MMSE.Bounded

/-- The series of `1 / (n log n)` diverges. -/
theorem not_summable_inv_mul_log :
    ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log n)) := by
  intro h
  have h1 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log n)) 1).mpr h
  have h2 := (summable_condensed_iff_of_nonneg
    (f := fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
    (fun n ↦ by
      have : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      positivity)
    (fun m n hm hmn ↦ by
      have hm' : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hm
      have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
      have hl : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos hm'
      have hl' := Real.log_le_log (by linarith) hmn'
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hmn' hl' hl.le (by linarith)))).mpr h1
  have h3 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (h2.mul_left (2 * Real.log 2))
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hc : (((2 ^ k + 1 : ℕ)) : ℝ) = 2 ^ k + 1 := by push_cast; ring
    rw [hc]
    have hle : (2 : ℝ) ^ k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; linarith
    have hlog : Real.log (2 ^ k + 1) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hle
    have hpos : 0 < Real.log ((2 : ℝ) ^ k + 1) := Real.log_pos (by linarith)
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show 2 * Real.log 2 * (2 ^ k * (1 / ((2 ^ k + 1) * Real.log (2 ^ k + 1))))
      = (2 * Real.log 2 * 2 ^ k) / ((2 ^ k + 1) * Real.log (2 ^ k + 1)) by ring,
      div_le_div_iff₀ hk (by positivity), one_mul]
    calc ((2 : ℝ) ^ k + 1) * Real.log (2 ^ k + 1)
        ≤ (2 * 2 ^ k) * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
          mul_le_mul (by linarith) hlog hpos.le (by positivity)
      _ = 2 * Real.log 2 * 2 ^ k * ((k + 1 : ℕ) : ℝ) := by ring
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp h3)

/-- Costs with a finite sum are below any fixed multiple of
`1 / (log R * log (log R))`, `R = 2 ^ n`, for infinitely many `n`. -/
theorem frequently_light {e : ℕ → ℝ} (h0 : ∀ n, 0 ≤ e n) (hs : Summable e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, e n * (Real.log (2 ^ n) * Real.log (Real.log (2 ^ n))) < ε := by
  by_contra hcon
  rw [not_frequently] at hcon
  refine not_summable_inv_mul_log
    (Summable.of_norm_bounded_eventually_nat (hs.mul_left ε⁻¹) ?_)
  filter_upwards [hcon, eventually_ge_atTop 2] with n hn h2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have l2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have l2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  rw [not_lt, Real.log_pow] at hn
  have h1 : 1 < (n : ℝ) * Real.log 2 := by nlinarith
  have h3 : (n : ℝ) * Real.log 2 ≤ n := by nlinarith
  have h4 : Real.log (n * Real.log 2) ≤ Real.log n := Real.log_le_log (by linarith) h3
  have h5 : 0 < Real.log (n * Real.log 2) := Real.log_pos h1
  have h6 : ε ≤ e n * (n * Real.log n) := hn.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 h5.le (by linarith)) (h0 n))
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), mul_assoc,
    inv_mul_eq_div, le_div_iff₀ hε, one_mul]
  exact h6

/-- A sequence of passages along which the cost beats the two logarithms. -/
theorem exists_light_passages {e : ℕ → ℝ} (h0 : ∀ n, 0 ≤ e n) (hs : Summable e) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ e (φ j) * (Real.log (2 ^ φ j) * Real.log (Real.log (2 ^ φ j))))
        atTop (nhds 0) := by
  have h (j : ℕ) : ∃ᶠ n : ℕ in atTop,
      e n * (Real.log (2 ^ n) * Real.log (Real.log (2 ^ n))) < 1 / ((j : ℝ) + 1) ∧ 2 ≤ n :=
    (frequently_light h0 hs (by positivity)).and_eventually (eventually_ge_atTop 2)
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently h
  refine ⟨φ, hφ, squeeze_zero (fun j ↦ ?_) (fun j ↦ (hP j).1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hn2 : (2 : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast (hP j).2
  have l2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rw [Real.log_pow]
  have h1 : 1 < (φ j : ℝ) * Real.log 2 := by nlinarith
  exact mul_nonneg (h0 _) (mul_nonneg (by linarith) (Real.log_pos h1).le)

private theorem geometric_tail (m N : ℕ) :
    ∑ n ∈ range N, (if m ≤ n then (1 / 2 : ℝ) ^ (n - m) else 0)
      ≤ if m ≤ N then 2 - 2 * (1 / 2 : ℝ) ^ (N - m) else 0 := by
  induction N with
  | zero => by_cases h : m ≤ 0 <;> simp [h]
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h : m ≤ N
    · have h' : m ≤ N + 1 := by omega
      rw [if_pos h] at ih ⊢
      rw [if_pos h', show N + 1 - m = (N - m) + 1 by omega, pow_succ]
      linarith
    · rw [if_neg h] at ih ⊢
      by_cases h' : m ≤ N + 1
      · rw [if_pos h', show N + 1 - m = 0 by omega, pow_zero, add_zero]
        exact ih.trans (by norm_num)
      · rw [if_neg h']; linarith

/-- At a fixed time the weights of the passages decrease geometrically, so
overlapping passages count the time at most `2 * L` times. -/
theorem passage_weight {S : ℕ → ℝ} (hS : Monotone S) {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (N : ℕ) :
    ∑ n ∈ range N, (if S n ≤ t ∧ t ≤ S n + L * 2 ^ n then (t - S n) / 2 ^ n else 0)
      ≤ 2 * L := by
  by_cases hex : ∃ n, S n ≤ t ∧ t ≤ S n + L * 2 ^ n
  · classical
    let m := Nat.find hex
    have hm : S m ≤ t ∧ t ≤ S m + L * 2 ^ m := Nat.find_spec hex
    have hterm (n : ℕ) :
        (if S n ≤ t ∧ t ≤ S n + L * 2 ^ n then (t - S n) / 2 ^ n else 0)
          ≤ L * (if m ≤ n then (1 / 2 : ℝ) ^ (n - m) else 0) := by
      by_cases hn : S n ≤ t ∧ t ≤ S n + L * 2 ^ n
      · have hmn : m ≤ n := Nat.find_min' hex hn
        rw [if_pos hn, if_pos hmn, div_le_iff₀ (by positivity)]
        have hp : (1 / 2 : ℝ) ^ (n - m) * 2 ^ n = 2 ^ m := by
          conv_lhs => rw [show n = (n - m) + m by omega]
          rw [Nat.add_sub_cancel, pow_add, ← mul_assoc, ← mul_pow,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
        rw [mul_assoc, hp]
        linarith [hS hmn, hm.2]
      · rw [if_neg hn]
        split_ifs <;> positivity
    calc _ ≤ ∑ n ∈ range N, L * (if m ≤ n then (1 / 2 : ℝ) ^ (n - m) else 0) :=
          sum_le_sum fun n _ ↦ hterm n
      _ = L * ∑ n ∈ range N, (if m ≤ n then (1 / 2 : ℝ) ^ (n - m) else 0) := by rw [mul_sum]
      _ ≤ L * 2 := by
          refine mul_le_mul_of_nonneg_left ((geometric_tail m N).trans ?_) hL
          split_ifs
          · have : (0 : ℝ) ≤ (1 / 2) ^ (N - m) := by positivity
            linarith
          · norm_num
      _ = 2 * L := mul_comm _ _
  · rw [sum_eq_zero fun n _ ↦ if_neg fun h ↦ hex ⟨n, h⟩]
    positivity

/-- The weighted costs of the initial parts of all passages have a finite sum. -/
theorem summable_passages {S : ℕ → ℝ} (hS : Monotone S) {L : ℝ} (hL : 0 ≤ L)
    {v : ℝ → ℝ} (hv : Integrable v) (hv0 : ∀ t, 0 ≤ v t) :
    Summable (fun n : ℕ ↦ ∫ t, (if S n ≤ t ∧ t ≤ S n + L * 2 ^ n
      then (t - S n) / 2 ^ n else 0) * v t) := by
  let w := fun (n : ℕ) (t : ℝ) ↦
    if S n ≤ t ∧ t ≤ S n + L * 2 ^ n then (t - S n) / 2 ^ n else (0 : ℝ)
  have hw0 (n : ℕ) (t : ℝ) : 0 ≤ w n t := by
    dsimp only [w]
    split_ifs with h
    · exact div_nonneg (by linarith [h.1]) (by positivity)
    · exact le_rfl
  have hwL (n : ℕ) (t : ℝ) : w n t ≤ L := by
    dsimp only [w]
    split_ifs with h
    · rw [div_le_iff₀ (by positivity)]; linarith [h.2]
    · exact hL
  have hwm (n : ℕ) : Measurable (w n) :=
    Measurable.ite (measurableSet_Icc (a := S n) (b := S n + L * 2 ^ n))
      ((measurable_id.sub_const _).div_const _) measurable_const
  have hi (n : ℕ) : Integrable (fun t ↦ w n t * v t) := by
    refine (hv.const_mul L).mono' ((hwm n).aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 n t) (hv0 t))]
    exact mul_le_mul_of_nonneg_right (hwL n t) (hv0 t)
  refine summable_of_sum_range_le (c := ∫ t, 2 * L * v t)
    (fun n ↦ integral_nonneg fun t ↦ mul_nonneg (hw0 n t) (hv0 t)) fun N ↦ ?_
  rw [← integral_finset_sum _ fun n _ ↦ hi n]
  refine integral_mono (integrable_finset_sum _ fun n _ ↦ hi n) (hv.const_mul _) fun t ↦ ?_
  dsimp only
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (passage_weight hS hL t N) (hv0 t)

end MMSE.Bounded
