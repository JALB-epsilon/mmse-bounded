import Motion.Comparison
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Bisection of a time interval. Intervals with few nearby zeros are divided until their length
is below two, and the others are kept. A slow path passes through the endpoints. -/

noncomputable section
open Set Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

/-- Largest distance to the final position during the interval of length `d` before `τ`. -/
def swing (Z : ℝ → ℂ) (i : ℝ × ℝ) : ℝ := sSup ((fun s ↦ ‖Z s - Z i.1‖) '' Icc (i.1 - i.2) i.1)

theorem le_swing {Z : ℝ → ℂ} {i : ℝ × ℝ} (hZ : ContinuousOn Z (Icc (i.1 - i.2) i.1)) {s : ℝ}
    (hs : s ∈ Icc (i.1 - i.2) i.1) : ‖Z s - Z i.1‖ ≤ swing Z i :=
  le_csSup (isCompact_Icc.image_of_continuousOn (hZ.sub continuousOn_const).norm).bddAbove
    (mem_image_of_mem _ hs)

theorem swing_le {Z : ℝ → ℂ} {i : ℝ × ℝ} (hi : 0 ≤ i.2) {C : ℝ}
    (h : ∀ s ∈ Icc (i.1 - i.2) i.1, ‖Z s - Z i.1‖ ≤ C) : swing Z i ≤ C :=
  csSup_le ((nonempty_Icc.mpr (by linarith)).image _) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

theorem swing_nonneg {Z : ℝ → ℂ} {i : ℝ × ℝ} (hi : 0 ≤ i.2)
    (hZ : ContinuousOn Z (Icc (i.1 - i.2) i.1)) : 0 ≤ swing Z i :=
  (norm_nonneg _).trans (le_swing hZ ⟨by linarith, le_rfl⟩)

/-- A continuous path of small speed, off finitely many times. -/
def Slow (x : ℝ → ℝ) (ν : ℝ) : Prop :=
  Continuous x ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ t ∉ F, ∃ w, HasDerivAt x w t ∧ |w| ≤ ν

theorem Slow.lipschitz {x : ℝ → ℝ} {ν s t : ℝ} (h : Slow x ν) (hst : s ≤ t) :
    |x s - x t| ≤ ν * (t - s) := by
  obtain ⟨hc, F, hF, hd⟩ := h
  have h1 := compare_finite (f := x) (c := ν) hF hst hc.continuousOn fun u _ hn ↦ by
    obtain ⟨w, hw, hw'⟩ := hd u hn
    exact ⟨x, w, hw, (abs_le.mp hw').1, rfl, .of_forall fun _ ↦ le_rfl⟩
  have h2 := compare_finite (f := fun u ↦ -x u) (c := ν) hF hst hc.neg.continuousOn
    fun u _ hn ↦ by
      obtain ⟨w, hw, hw'⟩ := hd u hn
      exact ⟨_, -w, hw.neg, by linarith [(abs_le.mp hw').2], rfl, .of_forall fun _ ↦ le_rfl⟩
  rw [abs_le]
  constructor <;> linarith

theorem Slow.linear (x₀ τ : ℝ) {m ν : ℝ} (hm : |m| ≤ ν) : Slow (fun t ↦ x₀ + m * (t - τ)) ν :=
  ⟨by fun_prop, ∅, finite_empty, fun t _ ↦ ⟨m, by
    simpa using (((hasDerivAt_id t).sub_const τ).const_mul m).const_add x₀, hm⟩⟩

theorem Slow.join {x x' : ℝ → ℝ} {ν τ : ℝ} (h : Slow x ν) (h' : Slow x' ν) (he : x τ = x' τ) :
    Slow (fun t ↦ if t ≤ τ then x t else x' t) ν := by
  obtain ⟨hc, F, hF, hd⟩ := h
  obtain ⟨hc', F', hF', hd'⟩ := h'
  refine ⟨hc.if_le hc' continuous_id continuous_const fun t ht ↦ ?_, insert τ (F ∪ F'),
    (hF.union hF').insert τ, fun t ht ↦ ?_⟩
  · have : t = τ := ht
    rw [this, he]
  · simp only [mem_insert_iff, mem_union, not_or] at ht
    rcases lt_or_gt_of_ne ht.1 with hlt | hgt
    · obtain ⟨w, hw, hw'⟩ := hd t ht.2.1
      refine ⟨w, hw.congr_of_eventuallyEq ?_, hw'⟩
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact if_pos (le_of_lt hs)
    · obtain ⟨w, hw, hw'⟩ := hd' t ht.2.2
      refine ⟨w, hw.congr_of_eventuallyEq ?_, hw'⟩
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact if_neg (not_le.mpr hs)

/-- The bounds on the longer interval that are carried along in the bisection. -/
def Held (Z : ℝ → ℂ) (η : ℝ) (i : ℝ × ℝ) : Prop :=
  (∀ t ∈ Icc (i.1 - 3 * i.2) i.1, |(Z t).re - (Z i.1).re| ≤ 2 * η * i.2) ∧
    ∀ t ∈ Icc (i.1 - 3 * i.2) i.1, |(Z t).im - (Z i.1).im| ≤ 4 * η * i.2

variable {Z : ℝ → ℂ} {η D T : ℝ} {Q : ℝ × ℝ → Prop}

/-- The final intervals below a given one. -/
structure Leaves (Z : ℝ → ℂ) (η : ℝ) (Q : ℝ × ℝ → Prop) (τ d : ℝ) (S : Finset (ℝ × ℝ))
    (x : ℝ → ℝ) : Prop where
  size : ∀ i ∈ S, 1 ≤ i.2 ∧ i.2 ≤ d ∧ τ - d ≤ i.1 - i.2 ∧ i.1 ≤ τ
  held : ∀ i ∈ S, Held Z η i
  kind : ∀ i ∈ S, Q i → i.2 < 2
  disj : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun i ↦ Ioo (i.1 - i.2) i.1
  move : ∀ s ∈ Icc (τ - d) τ, ‖Z s - Z τ‖ ≤ ∑ i ∈ S, swing Z i
  slow : Slow x (2 * η)
  right : x τ = (Z τ).re
  left : x (τ - d) = (Z (τ - d)).re
  ends : ∀ i ∈ S, x i.1 = (Z i.1).re

theorem Leaves.single {τ d : ℝ} (hd : 1 ≤ d) (hZ : ContinuousOn Z (Icc (τ - d) τ))
    (h : Held Z η (τ, d)) (hQ : Q (τ, d) → d < 2) :
    ∃ x, Leaves Z η Q τ d {(τ, d)} x := by
  have hd0 : 0 < d := by linarith
  have hm : |((Z τ).re - (Z (τ - d)).re) / d| ≤ 2 * η := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_sub_comm]
    exact h.1 (τ - d) ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, Slow.linear (Z τ).re τ hm, by simp, by field_simp; ring, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact ⟨hd, le_rfl, le_rfl, le_rfl⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact h
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hQ
  · simp
  · intro s hs
    rw [Finset.sum_singleton]
    exact le_swing (i := (τ, d)) hZ hs
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp

theorem Leaves.merge {τ d : ℝ} {S S' : Finset (ℝ × ℝ)} {x x' : ℝ → ℝ} (hd : 0 < d)
    (hZ : ContinuousOn Z (Icc (τ - 2 * d) τ))
    (h : Leaves Z η Q (τ - d) d S x) (h' : Leaves Z η Q τ d S' x') :
    ∃ S'' x'', Leaves Z η Q τ (2 * d) S'' x'' := by
  classical
  have hdis : Disjoint S S' := Finset.disjoint_left.mpr fun i hi hi' ↦ by
    linarith [(h.size i hi).1, (h.size i hi).2.2.2, (h'.size i hi').2.2.1]
  have hsw {i : ℝ × ℝ} (hi : i ∈ S ∪ S') : 0 ≤ swing Z i := by
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨a1, a2, a3, a4⟩ := h.size i hi
      exact swing_nonneg (by linarith) (hZ.mono (Icc_subset_Icc (by linarith) (by linarith)))
    · obtain ⟨a1, a2, a3, a4⟩ := h'.size i hi
      exact swing_nonneg (by linarith) (hZ.mono (Icc_subset_Icc (by linarith) (by linarith)))
  refine ⟨S ∪ S', fun t ↦ if t ≤ τ - d then x t else x' t, ?_, ?_, ?_, ?_, ?_,
    h.slow.join h'.slow (h.right.trans h'.left.symm), ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨a1, a2, a3, a4⟩ := h.size i hi
      exact ⟨a1, by linarith, by linarith, by linarith⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h'.size i hi
      exact ⟨a1, by linarith, by linarith, by linarith⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact h.held i hi
    · exact h'.held i hi
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact h.kind i hi
    · exact h'.kind i hi
  · rw [Finset.coe_union, pairwiseDisjoint_union]
    refine ⟨h.disj, h'.disj, fun i hi j hj _ ↦ Set.disjoint_left.mpr fun t ht ht' ↦ ?_⟩
    linarith [(h.size i hi).2.2.2, (h'.size j hj).2.2.1, ht.2, ht'.1]
  · intro s hs
    rw [Finset.sum_union hdis]
    rcases le_total s (τ - d) with h1 | h1
    · have a1 := h.move s ⟨by linarith [hs.1], h1⟩
      have a2 := h'.move (τ - d) ⟨le_rfl, by linarith⟩
      calc ‖Z s - Z τ‖ = ‖(Z s - Z (τ - d)) + (Z (τ - d) - Z τ)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add a1 a2)
    · have a1 := h'.move s ⟨h1, hs.2⟩
      have a2 : 0 ≤ ∑ i ∈ S, swing Z i :=
        Finset.sum_nonneg fun i hi ↦ hsw (Finset.mem_union_left _ hi)
      linarith
  · rw [if_neg (by linarith)]; exact h'.right
  · rw [if_pos (by linarith), show τ - 2 * d = τ - d - d by ring]; exact h.left
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [if_pos (h.size i hi).2.2.2]; exact h.ends i hi
    · obtain ⟨a1, a2, a3, a4⟩ := h'.size i hi
      rw [if_neg (by linarith)]; exact h'.ends i hi

/-- The bisection. -/
theorem exists_leaves (hη : 0 ≤ η) (hZ : ContinuousOn Z (Icc (T - 3 * D) T))
    (hstep : ∀ i : ℝ × ℝ, 1 ≤ i.2 → i.2 ≤ D → T - D ≤ i.1 - i.2 → i.1 ≤ T → Q i → Held Z η i →
      (∀ t ∈ Icc (i.1 - 2 * i.2) i.1, |(Z t).re - (Z i.1).re| ≤ η / 2 * i.2) ∧
        ∀ t ∈ Icc (i.1 - 3 * i.2) i.1, |(Z t).im - (Z i.1).im| ≤ η * i.2)
    (m : ℕ) : ∀ δ τ : ℝ, 1 ≤ δ → δ < 2 → 2 ^ m * δ ≤ D → T - D ≤ τ - 2 ^ m * δ → τ ≤ T →
      Held Z η (τ, 2 ^ m * δ) → ∃ S x, Leaves Z η Q τ (2 ^ m * δ) S x := by
  induction m with
  | zero =>
    intro δ τ h1 h2 h3 h4 h5 h6
    rw [pow_zero, one_mul] at h3 h4 h6 ⊢
    exact ⟨_, Leaves.single h1 (hZ.mono (Icc_subset_Icc (by linarith) h5)) h6 fun _ ↦ h2⟩
  | succ m ih =>
    intro δ τ h1 h2 h3 h4 h5 h6
    set d := 2 ^ m * δ with hd
    have hd2 : 2 ^ (m + 1) * δ = 2 * d := by rw [hd, pow_succ]; ring
    have hd1 : 1 ≤ d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) h1
    rw [hd2] at h3 h4 h6 ⊢
    by_cases hQ : Q (τ, 2 * d)
    · obtain ⟨s1, s2⟩ := hstep (τ, 2 * d) (by dsimp only; linarith) h3 h4 h5 hQ h6
      dsimp only at s1 s2
      have hηd : 0 ≤ η * d := by positivity
      obtain ⟨S', x', hS'⟩ := ih δ τ h1 h2 (by linarith) (by linarith) h5
        ⟨fun t ht ↦ (s1 t ⟨by linarith [ht.1], ht.2⟩).trans (by dsimp only; linarith),
          fun t ht ↦ (s2 t ⟨by linarith [ht.1], ht.2⟩).trans (by dsimp only; linarith)⟩
      obtain ⟨S, x, hS⟩ := ih δ (τ - d) h1 h2 (by linarith) (by linarith) (by linarith)
        ⟨fun t ht ↦ by
          dsimp only at ht ⊢
          have a1 := s1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have a2 := s1 (τ - d) ⟨by linarith, by linarith⟩
          rw [abs_le] at a1 a2 ⊢
          constructor <;> linarith,
        fun t ht ↦ by
          dsimp only at ht ⊢
          have a1 := s2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have a2 := s2 (τ - d) ⟨by linarith, by linarith⟩
          rw [abs_le] at a1 a2 ⊢
          constructor <;> linarith⟩
      exact Leaves.merge (by linarith) (hZ.mono (Icc_subset_Icc (by linarith) h5)) hS hS'
    · exact ⟨_, Leaves.single (by linarith) (hZ.mono (Icc_subset_Icc (by linarith) h5)) h6
        fun h ↦ absurd h hQ⟩

end MMSE.Bounded
