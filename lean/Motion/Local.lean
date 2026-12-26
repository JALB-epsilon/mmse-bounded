import Motion.Cutoff

/-! Motion estimates for projected points with local velocity data. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t₀ t₁ a A B M J D : ℝ} {E : Set ℝ} {p : ℝ → ι → ℝ} {x : ℝ → ℝ}

/-- The witnesses in the original space need only be supplied instantaneously.
Constant entries in the projected list may stand for points outside the cutoff. -/
def LocalForces (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B M J : ℝ) (p : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∃ (z d : ι → V) (F : ι → ι → V) (L : ι → V →L[ℝ] ℝ),
    (∀ i, ‖d i‖ ≤ B) ∧ (∀ i j, F i j = -F j i) ∧
    (∀ i j, ‖z i - z j‖ * ‖F i j‖ ≤ A) ∧
    (∀ i j, |p t i - p t j| ≤ M * ‖z i - z j‖) ∧
    (∀ i, ‖L i‖ ≤ M) ∧ (∀ i j, ‖L i - L j‖ ≤ J * ‖z i - z j‖) ∧
    (∀ i, HasDerivAt (fun s ↦ p s i) (L i (d i + ∑ j, F i j)) t)

theorem local_evolution (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → LocalForces V A B M J p t) :
    Evolution (M ^ 2 * A) (M * B + Fintype.card ι * (J * A / 2)) p t₀ t₁ E := by
  refine ⟨hab, he, hp, ?_⟩
  intro t ht hn
  obtain ⟨z, d, F, L, hd, hf, hb, hz, hL, hL', hv⟩ := h t ht hn
  exact ⟨_, hv, project_force hM hJ hd hf hb hz hL hL' (fun _ ↦ rfl)⟩

/-- Estimate at a fixed scale. The test path need not be a listed point.
Only its velocity where the projected points have low total weight is used. -/
theorem local_motion (ha : 0 < a) (hA : 0 ≤ A) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E →
      ∃ (z d : ι → V) (F : ι → ι → V) (L : ι → V →L[ℝ] ℝ),
        (∀ i, ‖d i‖ ≤ B) ∧ (∀ i j, F i j = -F j i) ∧
        (∀ i j, ‖z i - z j‖ * ‖F i j‖ ≤ A) ∧
        (∀ i j, |p t i - p t j| ≤ M * ‖z i - z j‖) ∧
        (∀ i, ‖L i‖ ≤ M) ∧ (∀ i j, ‖L i - L j‖ ≤ J * ‖z i - z j‖) ∧
        (∀ i, HasDerivAt (fun s ↦ p s i) (L i (d i + ∑ j, F i j)) t))
    (hx : ContinuousOn x (Icc t₀ t₁))
    (hs : ∀ t ∈ Ioo t₀ t₁, t ∉ E → (∑ i, 2 * a / (a + |x t - p t i|)) ≤ 1 →
      ∃ d, HasDerivAt x d t ∧
        |d| ≤ M ^ 2 * A / (4 * a) + (M * B + Fintype.card ι * (J * A / 2)))
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    |x t₀ - x t₁| ≤ (M ^ 2 * A / (4 * a) + (M * B + Fintype.card ι * (J * A / 2))) *
      (t₁ - t₀) + 4 * Fintype.card ι * a * log (1 + D / a) := by
  have hev := local_evolution (V := V) (A := A) (B := B) (p := p) hM hJ hab he hp h
  exact hev.follow (by positivity) ha hx hs hd

theorem local_path [Nonempty ι] (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → LocalForces V A B M J p t)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hs : ∀ t ∈ Ioo t₀ t₁, ∃ i, x t = p t i) :
    |x t₀ - x t₁| ≤ 2 * (M * B + Fintype.card ι * (J * A / 2)) * (t₁ - t₀) +
    8 * √(M ^ 2 * A * Fintype.card ι * log (Fintype.card ι + 2) * (t₁ - t₀)) :=
  (local_evolution hM hJ hab he hp h).displacement (by positivity) (by positivity) hx hs

end MMSE.Motion
