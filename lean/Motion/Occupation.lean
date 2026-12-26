import Motion.Drift

/-! An integral estimate along a slowly moving line. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

/-- Integrated bound on the time spent near a moving line. The drift k
dominates the speed along the line and the residual force by a margin κ. -/
theorem occupation {ι : Type*} [Fintype ι]
    {a A B κ k t₀ t₁ D : ℝ} {p : ℝ → ι → ℝ} {x : ℝ → ℝ} {E : Set ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ∀ i, Continuous (fun t ↦ p t i)) (hx : Continuous x)
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ (d : ι → ℝ) (F : ι → ι → ℝ) (w : ℝ),
      (∀ i, |d i| ≤ B) ∧ (∀ i j, F i j = -F j i) ∧
      (∀ i j, |p t i - p t j| * |F i j| ≤ A) ∧
      (∀ i, HasDerivAt (fun s ↦ p s i) (k + (d i + ∑ j, F i j)) t) ∧
      HasDerivAt x w t ∧ A / (4 * a) + B + κ ≤ k - w)
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    (∫ t in t₀..t₁, κ * min 1 (∑ i, 2 * a / (a + |x t - p t i|))) ≤
       4 * Fintype.card ι * a * log (1 + D / a) := by
  let r := fun t ↦ κ * min 1 (load a (p t) (x t))
  let g := fun u ↦ ∫ t in t₀..u, r t
  have hr : Continuous r := continuous_const.mul (continuous_const.min
    (continuous_finset_sum Finset.univ (f := fun i t ↦ weight a (x t - p t i))
      fun i _ ↦ (continuous_weight ha).comp (hx.sub (hp i))))
  have hg (t) : HasDerivAt g (r t) t := intervalIntegral.integral_hasDerivAt_right
    (hr.intervalIntegrable _ _) (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hh := drift_estimate (k := k) (B := B) (p := p) ha hA hκ hab he
    (fun i ↦ (hp i).continuousOn) hx.continuousOn hcg.continuousOn (by
      intro t ht hn
      obtain ⟨d, F, w, hd, hf, hb, hv, hw, hl⟩ := h t ht hn
      refine ⟨_, w, r t, hv, ⟨d, F, hd, hf, hb, ?_⟩, hw, hl, hg t, le_rfl⟩
      intro i
      dsimp only
      ring) hd
  have hz : g t₀ = 0 := intervalIntegral.integral_same
  rw [hz, sub_zero] at hh
  exact hh

end MMSE.Motion
