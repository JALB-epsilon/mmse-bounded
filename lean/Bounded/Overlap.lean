import Bounded.Schedule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Overlaps of the time intervals used in consecutive passages, and first times. -/

noncomputable section
open MeasureTheory Filter

namespace MMSE.Bounded

/-- Weights with a bounded total give integrals with a finite sum. -/
theorem summable_integral_of_weights {w : ℕ → ℝ → ℝ} {B C : ℝ} {v : ℝ → ℝ}
    (hv : Integrable v) (hv0 : ∀ t, 0 ≤ v t) (hw0 : ∀ n t, 0 ≤ w n t)
    (hwB : ∀ n t, w n t ≤ B) (hwm : ∀ n, Measurable (w n))
    (hC : ∀ t N, ∑ n ∈ Finset.range N, w n t ≤ C) :
    Summable (fun n ↦ ∫ t, w n t * v t) := by
  have hi (n : ℕ) : Integrable (fun t ↦ w n t * v t) := by
    refine (hv.const_mul B).mono' ((hwm n).aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 n t) (hv0 t))]
    exact mul_le_mul_of_nonneg_right (hwB n t) (hv0 t)
  refine summable_of_sum_range_le (c := ∫ t, C * v t)
    (fun n ↦ integral_nonneg fun t ↦ mul_nonneg (hw0 n t) (hv0 t)) fun N ↦ ?_
  rw [← integral_finset_sum _ fun n _ ↦ hi n]
  refine integral_mono (integrable_finset_sum _ fun n _ ↦ hi n) (hv.const_mul _) fun t ↦ ?_
  dsimp only
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hC t N) (hv0 t)

/-- A time belongs to at most two of the extended long passages. -/
theorem long_overlap {S : ℕ → ℝ} (hS : Monotone S) {J E : ℝ} (hJ : 0 ≤ J) (hE : E < 2 * J)
    (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (if S n + J * 2 ^ n ≤ S (n + 1) ∧ S n ≤ t ∧
      t ≤ S (n + 1) + E * 2 ^ n then (1 : ℝ) else 0) ≤ 2 := by
  have key {a b c : ℕ} (hab : a < b) (hbc : b < c)
      (ha : t ≤ S (a + 1) + E * 2 ^ a) (hb : S b + J * 2 ^ b ≤ S (b + 1)) (hc : S c ≤ t) :
      False := by
    have h1 : S (a + 1) ≤ S b := hS hab
    have h2 : S (b + 1) ≤ S c := hS hbc
    have h3 : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
    have h4 : (0 : ℝ) < 2 ^ a := by positivity
    rw [pow_succ] at h3
    have h5 : J * (2 ^ a * 2) ≤ J * 2 ^ b := mul_le_mul_of_nonneg_left h3 hJ
    have h6 : E * 2 ^ a < 2 * J * 2 ^ a := mul_lt_mul_of_pos_right hE h4
    linarith
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  suffices h : (Finset.filter (fun n ↦ S n + J * 2 ^ n ≤ S (n + 1) ∧ S n ≤ t ∧
      t ≤ S (n + 1) + E * 2 ^ n) (Finset.range N)).card ≤ 2 by exact_mod_cast h
  by_contra hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hcon)
  obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.mp ha
  obtain ⟨-, b1, b2, b3⟩ := Finset.mem_filter.mp hb
  obtain ⟨-, c1, c2, c3⟩ := Finset.mem_filter.mp hc
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hac with h' | h' <;>
    rcases lt_or_gt_of_ne hbc with h'' | h''
  · exact key h h'' a3 b1 c2
  · exact key h' h'' a3 c1 b2
  · omega
  · exact key h' h c3 a1 b2
  · exact key h h' b3 a1 c2
  · omega
  · exact key h'' h' b3 c1 a2
  · exact key h'' h c3 b1 a2

/-- The first time at which a continuous function reaches a level. -/
theorem first_time {q : ℝ → ℝ} (hq : Continuous q) {T₀ r : ℝ} (h0 : q T₀ < r)
    (hex : ∃ t, T₀ ≤ t ∧ r ≤ q t) :
    ∃ τ, T₀ ≤ τ ∧ q τ = r ∧ ∀ t, T₀ ≤ t → t < τ → q t < r := by
  let A : Set ℝ := {t | T₀ ≤ t ∧ r ≤ q t}
  have hA : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hq)
  have hb : BddBelow A := ⟨T₀, fun t ht ↦ ht.1⟩
  have hτ : sInf A ∈ A := hA.csInf_mem hex hb
  have hlt : ∀ t, T₀ ≤ t → t < sInf A → q t < r := fun t ht h ↦ by
    by_contra hc
    exact absurd (csInf_le hb ⟨ht, not_lt.mp hc⟩) (not_le.mpr h)
  refine ⟨sInf A, hτ.1, ?_, hlt⟩
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc hτ.1 hq.continuousOn
    (⟨h0.le, hτ.2⟩ : r ∈ Set.Icc (q T₀) (q (sInf A)))
  have : sInf A ≤ t := csInf_le hb ⟨ht.1, hqt.ge⟩
  rw [← hqt, le_antisymm this ht.2]

/-- Differences over overlapping windows, summed in the other order. -/
theorem window_sum (g : ℕ → ℝ) (K m : ℕ) :
    ∑ i ∈ Finset.range m, (g i - g (i + K)) = ∑ l ∈ Finset.range K, (g l - g (l + m)) := by
  have h1 (i : ℕ) : g i - g (i + K) = ∑ l ∈ Finset.range K, (g (i + l) - g (i + l + 1)) :=
    (Finset.sum_range_sub' (fun l ↦ g (i + l)) K).symm
  have h2 (l : ℕ) : g l - g (l + m) = ∑ i ∈ Finset.range m, (g (i + l) - g (i + l + 1)) := by
    have h := Finset.sum_range_sub' (fun i ↦ g (l + i)) m
    rw [add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm i l, add_assoc]
  simp_rw [h1, h2]
  exact Finset.sum_comm

end MMSE.Bounded
