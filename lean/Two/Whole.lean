import Two.Swap

/-! **Compact laws are determined by their mean squared errors.** The statement on common indices is
proved, and with it the theorem without hypotheses. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}
  {a a' b b' : ℝ → ℝ}

/-- An index is common. -/
def Joint (P R : Measure ℝ) (a b : ℝ → ℝ) (l : ℕ) : Prop :=
  ∃ (z y : ℝ → ℂ) (C T₁ : ℝ), Symm.Common P R a b l l z y C T₁

/-- The nonnegative index of a zero or of its conjugate. -/
def upper (j : ℤ) : ℕ := if 0 ≤ j then j.toNat else (-1 - j).toNat

theorem upper_cases (j : ℤ) : (upper j : ℤ) = j ∨ (upper j : ℤ) = -1 - j := by
  unfold upper
  split_ifs with h
  · exact Or.inl (Int.toNat_of_nonneg h)
  · exact Or.inr (Int.toNat_of_nonneg (by omega))

/-- Three nonnegative common indices. -/
theorem three_joint (hP : IsCompact P.support) (hR : IsCompact R.support) (h : Symm.Shared P R a b) :
    ∃ s : Finset ℕ, 2 < s.card ∧ ∀ l ∈ s, Joint P R a b l := by
  obtain ⟨J, hJ, hc⟩ := h 6
  refine ⟨J.image upper, ?_, fun l hl ↦ ?_⟩
  · by_contra! h1
    have h2 : J ⊆ (J.image upper).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (J.image upper).image (fun n : ℕ ↦ -1 - (n : ℤ)) := fun j hj ↦ by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases upper_cases j with h | h
      · exact Or.inl ⟨upper j, Finset.mem_image_of_mem _ hj, h⟩
      · exact Or.inr ⟨upper j, Finset.mem_image_of_mem _ hj, by rw [h]; ring⟩
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    have h4 := Finset.card_image_le (s := J.image upper) (f := fun n : ℕ ↦ (n : ℤ))
    have h5 := Finset.card_image_le (s := J.image upper) (f := fun n : ℕ ↦ -1 - (n : ℤ))
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨z, y, C, T₁, h1⟩ := hc j hj
    rcases upper_cases j with h | h
    · exact ⟨z, y, C, T₁, by rw [h]; exact h1⟩
    · exact ⟨_, _, _, _, by rw [h]; exact common_conj hP hR h1⟩

theorem follows_late {μ : Measure ℝ} {α : ℝ → ℝ} {ζ : ℝ → ℂ} {i : ℤ} {C C' T₁ T₂ : ℝ}
    (h0 : ∀ T, 0 ≤ spread (posHalf μ) (negHalf μ) α T) (g : Follows μ α ζ i C T₁) (hC : C ≤ C')
    (hT : T₁ ≤ T₂) : Follows μ α ζ i C' T₂ := by
  have up (T : ℝ) := mul_le_mul_of_nonneg_right hC (h0 T)
  refine ⟨fun T h ↦ g.zero T (hT.trans h), fun T h ↦ (g.near T (hT.trans h)).trans (up T), fun T h ↦ ?_⟩
  obtain ⟨e, he, hw⟩ := g.weight T (hT.trans h)
  exact ⟨e, he.trans (up T), hw⟩

/-- The two laws form a pair as soon as they have two common indices. -/
theorem exists_pair (hP : Ends P K) (hR : Ends R K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (hB' : Balance (posHalf R) (negHalf R) K 0 b b') {l₁ l₂ : ℕ} (hl : l₁ ≠ l₂)
    (h₁ : Joint P R a b l₁) (h₂ : Joint P R a b l₂) :
    ∃ (C T₂ : ℝ) (u : ℝ → ℝ), Pair P R K a a' b b' C T₂ u := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have := hR.halves.neZero_right
  have := hR.halves.neZero_left
  obtain ⟨z, y, C₁, T₁, c1⟩ := h₁
  obtain ⟨z₁, y₁, C₂, T₂, c2⟩ := h₂
  have sP := hB.spread_nonneg
  have sR := hB'.spread_nonneg
  have t1 : T₁ ≤ max T₁ T₂ := le_max_left _ _
  have t2 : T₂ ≤ max T₁ T₂ := le_max_right _ _
  have m1 : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have m2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
  have hne : height (l₁ : ℤ) ^ 2 ≠ height (l₂ : ℤ) ^ 2 := by
    intro h
    have h1 : height l₁ = height l₂ :=
      (pow_left_inj₀ (height_pos l₁).le (height_pos l₂).le two_ne_zero).mp h
    rw [height, height] at h1
    have h2 := mul_right_cancel₀ Real.pi_pos.ne' h1
    exact hl (by exact_mod_cast add_right_cancel h2)
  obtain ⟨C, S, hC, hp⟩ := params_close hP hR hB hB' hne (follows_late sP c1.left m1 t1)
    (follows_late sR c1.right m1 t1) (fun T hT ↦ c1.weight T (t1.trans hT))
    (follows_late sP c2.left m2 t2) (follows_late sR c2.right m2 t2)
    (fun T hT ↦ c2.weight T (t2.trans hT))
  obtain ⟨u, S₁, -, hu, hu0, hus, huc⟩ := shift_close hP hR hB hB' hC (fun T hT ↦ (hp T hT).2.1)
  have e1 : S ≤ max S S₁ := le_max_left _ _
  have e2 : S₁ ≤ max S S₁ := le_max_right _ _
  exact ⟨C, max S S₁, u, hP, hR, hB, hB', hC, fun T hT ↦ (hp T (e1.trans hT)).1,
    fun T hT ↦ (hp T (e1.trans hT)).2.1, fun T hT ↦ (hp T (e1.trans hT)).2.2,
    fun T hT ↦ hu T (e2.trans_lt hT), hu0, hus.mono e2, huc.mono (Ioi_subset_Ioi e2)⟩

/-- **Two laws with many common indices are equal.** -/
theorem coincide : Symm.Coincide := by
  intro P R _ _ K a a' b b' hP hR hS
  by_contra hne
  obtain ⟨s, hs, hc⟩ := three_joint (Symm.ends_compact hP.ends) (Symm.ends_compact hR.ends) hS
  obtain ⟨l₁, h₁, l₂, h₂, hl⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  obtain ⟨C, T₂, u, h⟩ := exists_pair hP.ends hR.ends hP.balance hR.balance hl (hc l₁ h₁) (hc l₂ h₂)
  by_cases hal : Alone P K
  · obtain ⟨z, y, C₀, T₀, c⟩ := hc l₁ h₁
    exact h.alone hal hne c
  -- the modes of the difference
  have key (l : ℕ) (hl : l ∈ s) : ∃ (j : ℕ) (z z' z'' w w' : ℝ → ℂ) (C₁ T₁ : ℝ), j < 2 * l + 1 ∧
      Won P K a a' l z z' z'' w w' C₁ T₁ volume (tails P R) K j ∧
      Won P K a a' l z z' z'' (fun _ ↦ 0) (fun _ ↦ 0) C₁ T₁ P one K (2 * l + 1) := by
    obtain ⟨z, y, C₀, T₀, c⟩ := hc l hl
    obtain ⟨z', z'', w, w', C₁, T₁, j, h1, h2, h3⟩ := h.won hne hal c
    exact ⟨j, z, z', z'', w, w', C₁, T₁, h1, h2, h3⟩
  choose! j hj using key
  -- two of three indices have modes of the same parity
  obtain ⟨m, hm, n, hn, hmn, hp⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.range 2) (by rw [Finset.card_range]; exact hs) (f := fun l ↦ j l % 2)
    (fun l _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ two_pos)))
  obtain ⟨z₁, z₁', z₁'', w₁, w₁', C₁, T₁, i1, i2, i3⟩ := hj m hm
  obtain ⟨z₂, z₂', z₂'', w₂, w₂', C₂, T₂, -, k2, k3⟩ := hj n hn
  exact finish i2 k2 i3 k3 hmn hp i1

/-- **Compact laws are determined by their mean squared errors**, up to a shift and a reflection. -/
theorem identification {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (ha : Symm.Agreement μ ν l) : Symm.Congruent μ ν :=
  Symm.identification coincide hl hμ hν ha

end MMSE.Two
