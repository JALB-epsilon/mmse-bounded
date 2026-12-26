import Motion.Projection
import Motion.Scale

/-! Real trajectories with finitely many exceptional times. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a A B t₀ t₁ D : ℝ} {E : Set ℝ}
  {p : ℝ → ι → ℝ} {x : ℝ → ℝ}

/-- The indexed trajectories can collide. The equation is required only
on the complement of a finite set in the open time interval. -/
structure Evolution (A B : ℝ) (p : ℝ → ι → ℝ) (t₀ t₁ : ℝ) (E : Set ℝ) : Prop where
  ordered : t₀ ≤ t₁
  exceptions : E.Finite
  cont : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁)
  deriv : ∀ t ∈ Ioo t₀ t₁, t ∉ E →
    ∃ v : ι → ℝ, (∀ i, HasDerivAt (fun y ↦ p y i) (v i) t) ∧ Forces A B (p t) v

theorem Evolution.neg (h : Evolution A B p t₀ t₁ E) : Evolution A B (-p) t₀ t₁ E := by
  refine ⟨h.ordered, h.exceptions, fun i ↦ (h.cont i).neg, ?_⟩
  intro t ht hn
  obtain ⟨v, hv, hforce⟩ := h.deriv t ht hn
  exact ⟨-v, fun i ↦ (hv i).neg, hforce.neg⟩

theorem Evolution.one_sided (h : Evolution A B p t₀ t₁ E)
    (hA : 0 ≤ A) (ha : 0 < a)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hs : ∀ t ∈ Ioo t₀ t₁, ∃ i, x t = p t i)
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    x t₀ - x t₁ ≤ (A / (4 * a) + B) * (t₁ - t₀) +
      4 * Fintype.card ι * a * log (1 + D / a) := by
  refine projection (p := p) ha h.ordered h.exceptions h.cont hx ?_ hd
  intro t ht hn
  obtain ⟨v, hv, hforce⟩ := h.deriv t ht hn
  exact ⟨listed_speed ha (hs t ht), v, hv, hforce.control ha hA⟩

theorem Evolution.estimate (h : Evolution A B p t₀ t₁ E)
    (hA : 0 ≤ A) (ha : 0 < a)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hs : ∀ t ∈ Ioo t₀ t₁, ∃ i, x t = p t i)
    (hd : ∀ i, |p t₀ i - p t₁ i| ≤ D) (hdx : |x t₀ - x t₁| ≤ D) :
    |x t₀ - x t₁| ≤ (A / (4 * a) + B) * (t₁ - t₀) +
      4 * Fintype.card ι * a * log (1 + 2 * D / a) := by
  have hb (i) : |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ 2 * D := by
    rw [show x t₀ - p t₀ i - (x t₁ - p t₁ i) = x t₀ - x t₁ - (p t₀ i - p t₁ i) by ring]
    exact (abs_sub _ _).trans ((add_le_add hdx (hd i)).trans (two_mul D).symm.le)
  have hs' (t) (ht : t ∈ Ioo t₀ t₁) : ∃ i, (-x) t = (-p) t i := by
    obtain ⟨i, hi⟩ := hs t ht
    exact ⟨i, congrArg Neg.neg hi⟩
  rw [abs_le]
  refine ⟨?_, h.one_sided hA ha hx hs hb⟩
  rw [neg_le]
  have hlow := h.neg.one_sided (x := -x) (D := 2 * D) hA ha hx.neg hs' (by
    intro i
    simp only [Pi.neg_apply]
    rw [show -x t₀ - -p t₀ i - (-x t₁ - -p t₁ i) = -((x t₀ - p t₀ i) - (x t₁ - p t₁ i)) by ring,
      abs_neg]
    exact hb i)
  simpa only [Pi.neg_apply, neg_sub, neg_sub_neg] using hlow

/-- The number of points and elapsed time suffice. No diameter bound on the
configuration enters the result. The chosen path may change labels. -/
theorem Evolution.displacement [Nonempty ι] (h : Evolution A B p t₀ t₁ E)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hs : ∀ t ∈ Ioo t₀ t₁, ∃ i, x t = p t i) :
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
  apply max_le (h.estimate hA ha hx hs hd hdx)
  exact h.estimate (x := fun y ↦ p y j) hA ha (h.cont j) (fun _ _ ↦ ⟨j, rfl⟩) hd (hd j)

end MMSE.Motion
