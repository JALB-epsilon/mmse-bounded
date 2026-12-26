import Bounded.Covering

/-! Total motion of a zero over the terminal intervals of the subdivision.

On a good interval the motion is bounded by a small rate times the length and the
growth of `W`. On a bad interval it is bounded by the length, and `W` grows in
proportion to the length on an enlarged interval. -/

noncomputable section
open MeasureTheory Set

namespace MMSE.Bounded

variable {ι : Type*} [DecidableEq ι]

theorem terminal_sum (good bad : Finset ι) {t d δ : ι → ℝ} {D B c C₁ C₂ ν m M : ℝ} {W : ℝ → ℝ}
    (hD : 0 ≤ D) (hB : 0 < B) (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hν : 0 ≤ ν)
    (hd0 : ∀ i ∈ good ∪ bad, 0 ≤ d i)
    (hJ : ((good ∪ bad : Finset ι) : Set ι).PairwiseDisjoint fun i ↦ Ioo (t i - d i) (t i))
    (hin : ∀ i ∈ good ∪ bad, -D ≤ t i - d i ∧ t i ≤ 0)
    (hW : Monotone W) (hm : ∀ s, m ≤ W s) (hM : ∀ s, W s ≤ M)
    (hgood : ∀ i ∈ good, δ i ≤ C₁ * (ν * d i + (W (t i) - W (t i - d i))))
    (hbad : ∀ i ∈ bad, δ i ≤ C₂ * d i)
    (hinc : ∀ i ∈ bad, c * d i ≤ W (t i + B * d i) - W (t i - B * d i)) (hB1 : 1 ≤ B) :
    ∑ i ∈ good, δ i + ∑ i ∈ bad, δ i
      ≤ C₁ * (ν * D + (M - m)) + C₂ * (10 * B / c * (M - m)) := by
  have hg (i : ι) (hi : i ∈ good) : i ∈ good ∪ bad := Finset.mem_union_left _ hi
  have hb (i : ι) (hi : i ∈ bad) : i ∈ good ∪ bad := Finset.mem_union_right _ hi
  have hJg : (good : Set ι).PairwiseDisjoint fun i ↦ Ioo (t i - d i) (t i) :=
    hJ.subset fun i hi ↦ hg i hi
  have hmM : m ≤ M := (hm 0).trans (hM 0)
  -- lengths of the good intervals
  have h1 : ∑ i ∈ good, d i ≤ D := by
    have h := sum_length_le good (a := fun i ↦ t i - d i) (b := t) (m := -D) (M := 0)
      (by linarith) (fun i hi ↦ by linarith [hd0 i (hg i hi)]) hJg
      (fun i hi x hx ↦ ⟨(hin i (hg i hi)).1.trans hx.1.le, hx.2.le.trans (hin i (hg i hi)).2⟩)
    simp only [sub_sub_cancel] at h
    linarith
  -- growth of `W` over the good intervals, which may share endpoints
  have h2 : ∑ i ∈ good, (W (t i) - W (t i - d i)) ≤ M - m := by
    refine sum_length_le good (a := fun i ↦ W (t i - d i)) (b := fun i ↦ W (t i)) hmM
      (fun i hi ↦ hW (by linarith [hd0 i (hg i hi)])) ?_
      fun i _ x hx ↦ ⟨(hm _).trans hx.1.le, hx.2.le.trans (hM _)⟩
    intro i hi j hj hij
    have h : Disjoint (Ioo (t i - d i) (t i)) (Ioo (t j - d j) (t j)) := hJg hi hj hij
    rw [Ioo_disjoint_Ioo] at h
    refine Ioo_disjoint_Ioo.mpr ?_
    have hdi := hd0 i (hg i hi)
    have hdj := hd0 j (hg j hj)
    rcases le_total (t i) (t j) with hle | hle
    · rw [min_eq_left hle] at h
      rw [min_eq_left (hW hle)]
      rcases le_total (t i - d i) (t j - d j) with h' | h'
      · rw [max_eq_right h'] at h
        exact (hW h).trans (le_max_right _ _)
      · rw [max_eq_left h'] at h
        exact (hW h).trans (le_max_left _ _)
    · rw [min_eq_right hle] at h
      rw [min_eq_right (hW hle)]
      rcases le_total (t i - d i) (t j - d j) with h' | h'
      · rw [max_eq_right h'] at h
        exact (hW h).trans (le_max_right _ _)
      · rw [max_eq_left h'] at h
        exact (hW h).trans (le_max_left _ _)
  -- lengths of the bad intervals
  have h3 : ∑ i ∈ bad, d i ≤ 10 * B / c * (M - m) := by
    refine covering_sum bad (l := fun i ↦ t i - d i) (t := t) hB hc
      (fun i hi ↦ hd0 i (hb i hi)) ?_ ?_ hW hm hM hinc
    · simp only [sub_add_cancel]
      exact hJ.subset fun i hi ↦ hb i hi
    · intro i hi x hx
      have h := hd0 i (hb i hi)
      have h' : d i ≤ B * d i := le_mul_of_one_le_left h hB1
      constructor
      · linarith [hx.1]
      · have := hx.2; linarith
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ good, δ i ≤ ∑ i ∈ good, C₁ * (ν * d i + (W (t i) - W (t i - d i))) :=
          Finset.sum_le_sum hgood
      _ = C₁ * (ν * ∑ i ∈ good, d i + ∑ i ∈ good, (W (t i) - W (t i - d i))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by gcongr
  · calc ∑ i ∈ bad, δ i ≤ ∑ i ∈ bad, C₂ * d i := Finset.sum_le_sum hbad
      _ = C₂ * ∑ i ∈ bad, d i := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr

end MMSE.Bounded
