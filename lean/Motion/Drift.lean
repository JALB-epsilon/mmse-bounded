import Motion.Tracer

/-! Growth of a running maximum along a line with controlled speed. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {t₀ t₁ t a A B κ k D R : ℝ}
  {p : ℝ → ι → ℝ} {x g : ℝ → ℝ} {E : Set ℝ}

theorem drift_load (ha : 0 < a) (hA : 0 ≤ A) {q v : ι → ℝ}
    (h : Forces A B q (fun i ↦ v i - k))
    {s w : ℝ} (hl : load a q s ≤ 1) (hw : A / (4 * a) + B + κ ≤ k - w) :
    κ * load a q s ≤ (∑ i, weight a (s - q i) * v i) - load a q s * w := by
  have hh := h.control ha hA s hl
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
  have hn := mul_le_mul_of_nonneg_right hw (load_nonneg ha q s)
  unfold load at *
  linarith

theorem drift_contact (ha : 0 < a) (hr : 0 < R) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hleft : load a (p t) (x t + -R) < 1)
    {v : ι → ℝ} {w y : ℝ}
    (hp : ∀ i, HasDerivAt (fun s ↦ p s i) (v i) t)
    (h : Forces A B (p t) (fun i ↦ v i - k))
    (hx : HasDerivAt x w t) (hw : A / (4 * a) + B + κ ≤ k - w)
    (hg : HasDerivAt g y t) (hy : y ≤ κ * min 1 (load a (p t) (x t))) :
    Touch (fun s ↦ envelope a R (p s) (x s) - x s - g s) t 0 := by
  obtain ⟨u, hu, he, hl, hm⟩ := contact ha hr (p t) (x t) hleft
  have hy' : y ≤ κ * load a (p t) (x t + u) := by
    apply hy.trans
    apply mul_le_mul_of_nonneg_left _ hκ
    rcases hu.2.eq_or_lt with hu' | hu'
    · rw [hu', add_zero]
      exact min_le_right _ _
    · rw [hm hu']
      exact min_le_left _ _
  have hb := drift_load ha hA h hl hw
  have hd := ((potential_time ha hp (hx.add_const u)).fun_sub hx).fun_sub hg
  refine ⟨_, _, hd, ?_, ?_, ?_⟩
  · dsimp only
    linarith
  · dsimp only
    rw [he]
  · exact Eventually.of_forall fun s ↦ sub_le_sub_right
      (sub_le_sub_right (le_envelope ha (Ioc_subset_Icc_self hu) (p s) (x s)) _) _

/-- A lower bound for the change of the envelope minus the test line,
including the integrated contribution of points in its vicinity. -/
theorem drift_increase (ha : 0 < a) (hr : 0 < R) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (hx : ContinuousOn x (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁))
    (hl : ∀ t ∈ Icc t₀ t₁, load a (p t) (x t + -R) < 1)
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ (v : ι → ℝ) (w y : ℝ),
      (∀ i, HasDerivAt (fun s ↦ p s i) (v i) t) ∧ Forces A B (p t) (fun i ↦ v i - k) ∧
      HasDerivAt x w t ∧ A / (4 * a) + B + κ ≤ k - w ∧
      HasDerivAt g y t ∧ y ≤ κ * min 1 (load a (p t) (x t))) :
    g t₁ - g t₀ ≤ (envelope a R (p t₁) (x t₁) - x t₁) -
      (envelope a R (p t₀) (x t₀) - x t₀) := by
  have hc := ((cont_envelope ha R hp hx).sub hx).sub hg
  have hh := compare_finite (c := 0) he hab hc (by
    intro t ht hn
    obtain ⟨v, w, y, hv, hf, hw, hlw, hy, hly⟩ := h t ht hn
    exact drift_contact (p := p) (v := v) ha hr hA hκ (hl t (Ioo_subset_Icc_self ht))
      hv hf hw hlw hy hly)
  linarith

theorem drift_estimate (ha : 0 < a) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (hx : ContinuousOn x (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁))
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ (v : ι → ℝ) (w y : ℝ),
      (∀ i, HasDerivAt (fun s ↦ p s i) (v i) t) ∧ Forces A B (p t) (fun i ↦ v i - k) ∧
      HasDerivAt x w t ∧ A / (4 * a) + B + κ ≤ k - w ∧
      HasDerivAt g y t ∧ y ≤ κ * min 1 (load a (p t) (x t)))
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    g t₁ - g t₀ ≤ 4 * Fintype.card ι * a * log (1 + D / a) := by
  obtain ⟨R, hr, hl⟩ := far_left ha hp hx
  have hh := drift_increase ha hr hA hκ hab he hp hx hg hl h
  have hh' := offset (p := p t₀) (q := p t₁) (x := x t₀) (y := x t₁) ha hr hd
  linarith

end MMSE.Motion
