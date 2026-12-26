import Motion.Kernel

/-! Comparison by differentiable functions touching from below. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {f : ℝ → ℝ} {t v c a b : ℝ}

theorem deriv_right_nonpos (h : HasDerivAt f v t) (hmax : ∀ᶠ s in 𝓝[>] t, f s ≤ f t) :
    v ≤ 0 := by
  apply le_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
  filter_upwards [hmax, self_mem_nhdsWithin] with s hs (ht : t < s)
  exact (slope_nonpos_iff_of_le ht.le).mpr hs

theorem deriv_left_nonneg (h : HasDerivAt f v t) (hmax : ∀ᶠ s in 𝓝[<] t, f s ≤ f t) :
    0 ≤ v := by
  apply ge_of_tendsto (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [hmax, self_mem_nhdsWithin] with s hs (ht : s < t)
  rw [slope_comm]
  exact (slope_nonneg_iff_of_le ht.le).mpr hs

/-- A differentiable function touching from below with slope at least `-c`. -/
def Touch (f : ℝ → ℝ) (t c : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ∃ v : ℝ, HasDerivAt g v t ∧ -c ≤ v ∧
    f t = g t ∧ ∀ᶠ s in 𝓝 t, g s ≤ f s

theorem compare_open (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, Touch f t c) : f a - f b ≤ c * (b - a) := by
  by_contra! bad
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; simp at bad)
  obtain ⟨d, hd, hd'⟩ := exists_between
    ((lt_div_iff₀ (sub_pos.mpr hab')).mpr bad)
  have hd'' := (lt_div_iff₀ (sub_pos.mpr hab')).mp hd'
  let F := fun s ↦ f s + d * s
  have cf : ContinuousOn F (Icc a b) :=
    hc.add (continuous_const.mul continuous_id).continuousOn
  have hfa : F b < F a := by dsimp [F]; linarith
  have hu : ∀ᶠ u in 𝓝[>] a, F b < F u := by
    have hh : ContinuousWithinAt F (Ioi a) a :=
      (cf a (left_mem_Icc.mpr hab)).mono_of_mem_nhdsWithin
        (by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab')] with x (hx : a < x) (hy : x < b) using ⟨hx.le, hy.le⟩)
    exact hh.eventually (eventually_gt_nhds hfa)
  have hu' : ∀ᶠ u in 𝓝[>] a, F b < F u ∧ a < u ∧ u < b := by
    filter_upwards [hu, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab')]
      with u hfu hau hub using ⟨hfu, hau, hub⟩
  obtain ⟨u, hfu, hau, hub⟩ := hu'.exists
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hub.le)
    (cf.mono (Icc_subset_Icc hau.le le_rfl))
  have htb : t < b := lt_of_le_of_ne ht.2 (by
    rintro rfl
    exact hfu.not_ge (hmax (left_mem_Icc.mpr hub.le)))
  obtain ⟨g, v, hgv, hv, hgt, hg⟩ := h t ⟨hau.trans_le ht.1, htb⟩
  have hder : HasDerivAt (fun s ↦ g s + d * s) (v + d) t := by
    simpa only [mul_one] using hgv.fun_add ((hasDerivAt_id' t).const_mul d)
  have hvd := deriv_right_nonpos hder (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htb),
      mem_nhdsWithin_of_mem_nhds hg] with s (hs : t < s) (hsb : s < b) hgs
    have hh : F s ≤ F t := hmax (show s ∈ Icc u b from ⟨ht.1.trans hs.le, hsb.le⟩)
    dsimp [F] at hh
    rw [← hgt]
    exact (add_le_add_left hgs (d * s)).trans hh)
  linarith

/-- No derivative bound at a collision is needed. -/
theorem compare_finite {E : Set ℝ} (he : E.Finite) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, t ∉ E → Touch f t c) :
    f a - f b ≤ c * (b - a) := by
  induction E, he using Set.Finite.induction_on generalizing a b with
  | empty => exact compare_open hab hc fun t ht ↦ h t ht (notMem_empty _)
  | @insert x s _ _ ih =>
    by_cases hx : x ∈ Ioo a b
    · have h₁ := ih hx.1.le (hc.mono (Icc_subset_Icc le_rfl hx.2.le)) (by
        intro t ht hn
        exact h t ⟨ht.1, ht.2.trans hx.2⟩ (by simp [ht.2.ne, hn]))
      have h₂ := ih hx.2.le (hc.mono (Icc_subset_Icc hx.1.le le_rfl)) (by
        intro t ht hn
        exact h t ⟨hx.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hn]))
      linarith
    · apply ih hab hc
      intro t ht hn
      exact h t ht (by
        have htx : t ≠ x := by rintro rfl; exact hx ht
        simp [htx, hn])

end MMSE.Motion
