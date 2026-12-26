import Motion.Real

/-! Paths controlled only where the projected points have low total weight. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a A B t₀ t₁ D : ℝ} {E : Set ℝ}
  {p : ℝ → ι → ℝ} {x : ℝ → ℝ}

/-- No velocity estimate is required on the test path inside the region of
large weight. This includes all intersections with the moving points. -/
def Follows (a C : ℝ) (p : ℝ → ι → ℝ) (x : ℝ → ℝ) (t₀ t₁ : ℝ) (E : Set ℝ) : Prop :=
  ∀ t ∈ Ioo t₀ t₁, t ∉ E → load a (p t) (x t) ≤ 1 →
    ∃ d, HasDerivAt x d t ∧ |d| ≤ C

theorem load_neg (a : ℝ) (p : ι → ℝ) (s : ℝ) : load a (-p) (-s) = load a p s := by
  simp only [load, weight, Pi.neg_apply, neg_sub_neg, abs_sub_comm s]

theorem Follows.neg {C : ℝ} (h : Follows a C p x t₀ t₁ E) :
    Follows a C (-p) (-x) t₀ t₁ E := by
  intro t ht hn hl
  change load a (-(p t)) (-(x t)) ≤ 1 at hl
  rw [load_neg] at hl
  obtain ⟨d, hd, hb⟩ := h t ht hn hl
  exact ⟨-d, hd.neg, by rw [abs_neg]; exact hb⟩

theorem Evolution.follow_bound (h : Evolution A B p t₀ t₁ E) (hA : 0 ≤ A) (ha : 0 < a)
    (hx : ContinuousOn x (Icc t₀ t₁))
    (hs : Follows a (A / (4 * a) + B) p x t₀ t₁ E)
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    x t₀ - x t₁ ≤ (A / (4 * a) + B) * (t₁ - t₀) +
      4 * Fintype.card ι * a * log (1 + D / a) := by
  refine projection (p := p) ha h.ordered h.exceptions h.cont hx ?_ hd
  intro t ht hn
  obtain ⟨v, hv, hforce⟩ := h.deriv t ht hn
  refine ⟨?_, v, hv, hforce.control ha hA⟩
  intro hl
  obtain ⟨d, hd, hb⟩ := hs t ht hn hl
  exact ⟨d, hd, (abs_le.mp hb).1⟩

theorem Evolution.follow (h : Evolution A B p t₀ t₁ E)
    (hA : 0 ≤ A) (ha : 0 < a) (hx : ContinuousOn x (Icc t₀ t₁))
    (hs : Follows a (A / (4 * a) + B) p x t₀ t₁ E)
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    |x t₀ - x t₁| ≤ (A / (4 * a) + B) * (t₁ - t₀) +
      4 * Fintype.card ι * a * log (1 + D / a) := by
  rw [abs_le]
  refine ⟨?_, h.follow_bound hA ha hx hs hd⟩
  rw [neg_le]
  have hlow := h.neg.follow_bound (x := -x) (D := D) hA ha hx.neg hs.neg (by
    intro i
    simp only [Pi.neg_apply]
    rw [show -x t₀ - -p t₀ i - (-x t₁ - -p t₁ i) = -((x t₀ - p t₀ i) - (x t₁ - p t₁ i)) by ring,
      abs_neg]
    exact hd i)
  simpa only [Pi.neg_apply, neg_sub, neg_sub_neg] using hlow

theorem Evolution.follow_all [Nonempty ι] (h : Evolution A B p t₀ t₁ E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : ContinuousOn x (Icc t₀ t₁))
    (hs : ∀ a > 0, Follows a (A / (4 * a) + B) p x t₀ t₁ E) :
    |x t₀ - x t₁| ≤ 2 * B * (t₁ - t₀) +
      8 * √(A * Fintype.card ι * log (Fintype.card ι + 2) * (t₁ - t₀)) := by
  obtain ⟨j, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ |p t₀ i - p t₁ i|) Finset.univ_nonempty
  let D := max |x t₀ - x t₁| |p t₀ j - p t₁ j|
  have hdx : |x t₀ - x t₁| ≤ D := le_max_left _ _
  have hd (i) : |p t₀ i - p t₁ i| ≤ D :=
    (hm i (Finset.mem_univ _)).trans (le_max_right _ _)
  apply hdx.trans
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply optimize hn (sub_nonneg.mpr h.ordered) hA hB
  intro a ha
  apply max_le _ (h.estimate (x := fun y ↦ p y j) hA ha (h.cont j)
    (fun _ _ ↦ ⟨j, rfl⟩) hd (hd j))
  apply h.follow hA ha hx (hs a ha)
  intro i
  rw [show x t₀ - p t₀ i - (x t₁ - p t₁ i) = x t₀ - x t₁ - (p t₀ i - p t₁ i) by ring]
  exact (abs_sub _ _).trans ((add_le_add hdx (hd i)).trans (two_mul D).symm.le)

end MMSE.Motion
