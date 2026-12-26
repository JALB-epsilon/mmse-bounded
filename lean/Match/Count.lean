import Match.Point

/-! Comparison of the two sides of the equations at late times. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

/-- A law with its balance point, such that every continuous zero follows an index. -/
structure Framed (μ : Measure ℝ) (K : ℝ) (a a' : ℝ → ℝ) : Prop where
  ends : Ends μ K
  balance : Balance (posHalf μ) (negHalf μ) K 0 a a'
  follows : ∀ (z : ℝ → ℂ) (T₀ : ℝ), ContinuousOn z (Ici T₀) →
    (∀ T, T₀ ≤ T → heat μ T (z T) = 0) → ∃ (j : ℤ) (C T₁ : ℝ), Follows μ a z j C T₁

theorem exists_framed {μ : Measure ℝ} [IsFiniteMeasure μ] {K : ℝ} (h : Ends μ K) :
    ∃ a a', Framed μ K a a' := by
  obtain ⟨a,a',h1,h2⟩ := h.exists_follows
  exact ⟨a,a',h,h1,h2⟩

/-- The common size of the weights of a law. -/
def size (μ : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := Balance.bigB (posHalf μ) (negHalf μ) a T

/-- Late times at which the variances are small compared with `1 / T`. -/
structure Times (μ : Measure ℝ) (a : ℝ → ℝ) (x : ℕ → ℝ) : Prop where
  top : Tendsto x atTop atTop
  small : Tendsto (fun n => x n * spread (posHalf μ) (negHalf μ) a (x n)) atTop (𝓝 0)

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K L : ℝ} {a a' b b' : ℝ → ℝ} {x : ℕ → ℝ} {w c : ℂ} {t₀ : ℝ}

omit [IsProbabilityMeasure μ] in
lemma Framed.zero_right (h : Framed μ K a a') : NeZero (posHalf μ) := h.ends.halves.neZero_right

omit [IsProbabilityMeasure μ] in
lemma Framed.zero_left (h : Framed μ K a a') : NeZero (negHalf μ) := h.ends.halves.neZero_left

/-- Common times for two laws. -/
theorem exists_times (hμ : Framed μ K a a') (hν : Framed ν L b b') :
    ∃ x, Times μ a x ∧ Times ν b x := by
  have := hμ.zero_right; have := hμ.zero_left; have := hν.zero_right; have := hν.zero_left
  obtain ⟨T₁,-,h1⟩ := hμ.balance.integrable_spread
  obtain ⟨T₂,-,h2⟩ := hν.balance.integrable_spread
  have h3 : IntegrableOn (fun T => spread (posHalf μ) (negHalf μ) a T +
      spread (posHalf ν) (negHalf ν) b T) (Ici (max T₁ T₂)) :=
    (h1.mono_set (Ici_subset_Ici.mpr (le_max_left _ _))).add
      (h2.mono_set (Ici_subset_Ici.mpr (le_max_right _ _)))
  have n1 := hμ.balance.spread_nonneg
  have n2 := hν.balance.spread_nonneg
  obtain ⟨x,hx,hs⟩ := Bounded.Tilt.exists_times h3 fun T => add_nonneg (n1 T) (n2 T)
  refine ⟨x,⟨hx,?_⟩,⟨hx,?_⟩⟩
  · refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [hx.eventually_ge_atTop 0] with n hn using mul_nonneg hn (n1 _)
    · filter_upwards [hx.eventually_ge_atTop 0] with n hn
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (n2 _)) hn
  · refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [hx.eventually_ge_atTop 0] with n hn using mul_nonneg hn (n2 _)
    · filter_upwards [hx.eventually_ge_atTop 0] with n hn
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (n1 _)) hn

lemma Framed.size_pos (h : Framed μ K a a') (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, 0 < size μ a (x n) := by
  have := h.zero_right
  filter_upwards [hx.eventually (h.balance.tendsto_halfGap.eventually (lt_mem_nhds h.ends.pos))]
    with n hn
  exact h.balance.bigB_pos hn

lemma Framed.size_log (h : Framed μ K a a') (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => Real.log (size μ a (x n)) / x n) atTop (𝓝 (K^2/2)) :=
  (h.ends.tendsto_log_bigB h.balance).comp hx

/-- The number of weights of a law at a point and a Hermite root. -/
def count (μ : Measure ℝ) (w c : ℂ) : ℕ := Fintype.card {σ // Present μ w c σ}

omit [IsProbabilityMeasure μ] in
lemma count_le (w c : ℂ) : count μ w c ≤ 2 := by
  have h := Fintype.card_subtype_le (Present μ w c)
  rwa [Fintype.card_bool] at h

/-- Different zeros have different indices. -/
theorem Framed.index_ne (h : Framed μ K a a') {z z' : ℝ → ℂ} {j j' : ℤ} {C C' T₁ T₂ : ℝ}
    (hz : Follows μ a z j C T₁) (hz' : Follows μ a z' j' C' T₂)
    (hne : ∀ T, t₀ ≤ T → deriv (heat μ T) (z T) ≠ 0 → z T ≠ z' T) : j ≠ j' := by
  rintro rfl
  obtain ⟨T,h1,h2,h3⟩ := ((hz.eventually_eq h.ends h.balance hz').and
    ((hz.simple h.ends h.balance).and (eventually_ge_atTop t₀))).exists
  exact hne T h3 h2 h1

theorem Late.side (h : Framed μ K a a') (hx : Times μ a x)
    {Z : {σ // Present μ w c σ} → ℝ → ℂ} (hZ : Late μ w c t₀ Z) :
    Side x (fun n => ‖∑ σ : {σ // Present μ w c σ}, sg σ * weight μ (x n) (Z σ (x n))‖ /
      size μ a (x n)) (count μ w c) := by
  have := h.zero_right; have := h.zero_left
  choose j C T₁ hj using fun σ => h.follows (Z σ) t₀ (hZ.cont σ) (hZ.zero σ)
  have hpos := h.size_pos hx.top
  have hsg (σ : Bool) : ‖sg σ‖ = 1 := by cases σ <;> simp [sg]
  have hc := count_le (μ := μ) w c
  rcases (by omega : count μ w c = 0 ∨ count μ w c = 1 ∨ count μ w c = 2) with h0 | h1 | h2
  · rw [h0]
    have : IsEmpty {σ // Present μ w c σ} := Fintype.card_eq_zero_iff.mp h0
    exact Side.zero (Eventually.of_forall fun n => by simp)
  · rw [h1]
    obtain ⟨σ,hσ⟩ := Fintype.card_eq_one_iff.mp h1
    have h3 := ((hj σ).tendsto_scaled h.balance hx.top hx.small).norm
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I, one_mul] at h3
    refine Side.one (h3.congr' ?_)
    filter_upwards [hpos] with n hn
    rw [Fintype.sum_eq_single σ fun τ hτ => absurd (hσ τ) hτ, norm_mul, hsg, one_mul, scaled,
      norm_div, Complex.norm_real]
    exact congrArg _ (Real.norm_of_nonneg (le_of_lt hn))
  · rw [h2]
    obtain ⟨σ,τ,hne,huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset {σ // Present μ w c σ}).card = 2 from h2)
    have h3 := (hj σ).difference h.balance (hj τ) (h.index_ne (hj σ) (hj τ) (hZ.apart σ τ hne))
      hx.top hx.small
    have he : (fun n => ‖∑ σ : {σ // Present μ w c σ}, sg σ * weight μ (x n) (Z σ (x n))‖ /
        size μ a (x n)) =ᶠ[atTop]
        fun n => ‖scaled μ a (Z σ) (x n) - scaled μ a (Z τ) (x n)‖ := by
      filter_upwards [hpos] with n hn
      have h4 : sg τ = -sg σ := by
        have h5 : (σ:Bool) ≠ τ := fun h6 => hne (Subtype.ext h6)
        rcases σ with ⟨σ,_⟩
        rcases τ with ⟨τ,_⟩
        cases σ <;> cases τ <;> first | exact absurd rfl h5 | simp [sg]
      rw [huniv, Finset.sum_pair hne, h4, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, hsg,
        one_mul, scaled, scaled, ← sub_div, norm_div, Complex.norm_real]
      exact congrArg _ (Real.norm_of_nonneg (le_of_lt hn)).symm
    cases h3 with
    | two h5 => exact Side.two (h5.congr' he.symm)
    | small h5 h6 =>
      obtain ⟨ε,hε,h7⟩ := h6
      refine Side.small (h5.congr' he.symm) ⟨ε,hε,?_⟩
      filter_upwards [h7,he] with n h8 h9
      rw [h9]
      exact h8

/-- The equation at a point in terms of sizes. -/
theorem sizes {l : Filter ℝ} [l.NeBot] (hμc : IsCompact μ.support) (hνc : IsCompact ν.support)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (hμ : Framed μ K a a') (hν : Framed ν L b b')
    (hx : Times μ a x) (hy : Times ν b x) (hw : w ≠ 0) (c : ℂ) :
    ∃ s s' : ℕ → ℝ, Side x s (count μ w c) ∧ Side x s' (count ν w c) ∧
      ∀ᶠ n in atTop, size μ a (x n) * s n = size ν b (x n) * s' n := by
  obtain ⟨t₀,Z,Y,hZ,hY,h⟩ := one_point hμc hνc hl ha hw c
  refine ⟨_,_,hZ.side hμ hx,hY.side hν hy,?_⟩
  filter_upwards [hx.top.eventually_gt_atTop t₀, hμ.size_pos hx.top, hν.size_pos hx.top]
    with n h1 h2 h3
  rw [mul_div_cancel₀ _ h2.ne', mul_div_cancel₀ _ h3.ne', h _ h1]

/-- If the second law has no zeros, then neither has the first. -/
theorem no_weights {l : Filter ℝ} [l.NeBot] (hμc : IsCompact μ.support)
    (hνc : IsCompact ν.support) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (hμ : Framed μ K a a')
    (hw : w ≠ 0) (c : ℂ) (h0 : count ν w c = 0) : count μ w c = 0 := by
  have := hμ.zero_right; have := hμ.zero_left
  obtain ⟨x,hx,-⟩ := exists_times hμ hμ
  obtain ⟨t₀,Z,Y,hZ,hY,h⟩ := one_point hμc hνc hl ha hw c
  have : IsEmpty {σ // Present ν w c σ} := Fintype.card_eq_zero_iff.mp h0
  by_contra hne
  obtain ⟨h1,-⟩ := (hZ.side hμ hx).log hne hx.top
  obtain ⟨n,h2,h3⟩ := (h1.and (hx.top.eventually_gt_atTop t₀)).exists
  rw [h _ h3] at h2
  simp at h2

/-- One side is empty exactly when the other is, and a nonempty equation gives a common width. -/
theorem same_width {l : Filter ℝ} [l.NeBot] (hμc : IsCompact μ.support)
    (hνc : IsCompact ν.support) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (hμ : Framed μ K a a')
    (hν : Framed ν L b b') (hx : Times μ a x) (hy : Times ν b x) (hw : w ≠ 0)
    (hc : count μ w c ≠ 0) : count ν w c ≠ 0 ∧ K = L := by
  obtain ⟨s,s',h1,h2,h3⟩ := sizes hμc hνc hl ha hμ hν hx hy hw c
  obtain ⟨p1,l1⟩ := h1.log hc hx.top
  have hc' : count ν w c ≠ 0 := by
    intro h0
    rw [h0] at h2
    cases h2 with
    | zero h2 =>
      obtain ⟨n,h4,h5,h6,h7⟩ := (h2.and (h3.and (p1.and (hμ.size_pos hx.top)))).exists
      rw [h4, mul_zero] at h5
      exact (mul_pos h7 h6).ne' h5
  refine ⟨hc',?_⟩
  obtain ⟨p2,l2⟩ := h2.log hc' hx.top
  have h4 := (hμ.size_log hx.top).add l1
  have h5 := (hν.size_log hx.top).add l2
  have h6 : K^2/2+0 = L^2/2+0 := by
    refine tendsto_nhds_unique h4 (h5.congr' ?_)
    filter_upwards [h3,p1,p2,hμ.size_pos hx.top,hν.size_pos hx.top] with n e1 e2 e3 e4 e5
    rw [← add_div, ← add_div, ← Real.log_mul e4.ne' e2.ne', ← Real.log_mul e5.ne' e3.ne', e1]
  have := hμ.ends.pos
  have := hν.ends.pos
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp (by linarith)

/-- The possible limits of the ratio of the sizes. -/
theorem ratio_limit {l : Filter ℝ} [l.NeBot] (hμc : IsCompact μ.support)
    (hνc : IsCompact ν.support) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (hμ : Framed μ K a a')
    (hν : Framed ν L b b') (hx : Times μ a x) (hy : Times ν b x) (hw : w ≠ 0)
    (hc : count μ w c = 1) :
    (count ν w c = 1 ∧ Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 1)) ∨
      (count ν w c = 2 ∧ (Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 2) ∨
        Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 0))) := by
  have h0 := (same_width hμc hνc hl ha hμ hν hx hy hw (by rw [hc]; exact one_ne_zero)).1
  obtain ⟨s,s',h1,h2,h3⟩ := sizes hμc hνc hl ha hμ hν hx hy hw c
  rw [hc] at h1
  cases h1 with
  | one h1 =>
    have key {r : ℝ} (h4 : Tendsto s' atTop (𝓝 r)) :
        Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 r) := by
      have h5 := h4.div h1 one_ne_zero
      rw [div_one] at h5
      refine h5.congr' ?_
      filter_upwards [h3, h1.eventually (lt_mem_nhds one_pos), hν.size_pos hx.top] with n e1 e2 e3
      rw [Pi.div_apply, div_eq_div_iff e2.ne' e3.ne', mul_comm, ← e1]
    generalize hk : count ν w c = k at h2 h0
    cases h2 with
    | zero h4 => exact absurd rfl h0
    | one h4 => exact Or.inl ⟨rfl,key h4⟩
    | two h4 => exact Or.inr ⟨rfl,Or.inl (key h4)⟩
    | small h4 h5 => exact Or.inr ⟨rfl,Or.inr (key h4)⟩

/-- If both laws have an equation with a single weight, then all counts agree. -/
theorem same_count {l : Filter ℝ} [l.NeBot] (hμc : IsCompact μ.support)
    (hνc : IsCompact ν.support) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (ha' : Agreement ν μ l)
    (hμ : Framed μ K a a') (hν : Framed ν L b b') (hx : Times μ a x) (hy : Times ν b x)
    {w₁ w₂ c₁ c₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hc₁ : count μ w₁ c₁ = 1)
    (hc₂ : count ν w₂ c₂ = 1) :
    Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 1) ∧
      ∀ w c, w ≠ 0 → count μ w c = count ν w c := by
  have h1 := ratio_limit hμc hνc hl ha hμ hν hx hy hw₁ hc₁
  have h2 := ratio_limit hνc hμc hl ha' hν hμ hy hx hw₂ hc₂
  have hprod : ∀ᶠ n in atTop, size μ a (x n) / size ν b (x n) *
      (size ν b (x n) / size μ a (x n)) = 1 := by
    filter_upwards [hμ.size_pos hx.top, hν.size_pos hx.top] with n e1 e2
    field_simp
  have bad {r r' : ℝ} (h3 : Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 r))
      (h4 : Tendsto (fun n => size ν b (x n) / size μ a (x n)) atTop (𝓝 r')) : r*r' = 1 :=
    tendsto_nhds_unique (h3.mul h4) (tendsto_const_nhds.congr' (hprod.mono fun _ h => h.symm))
  have h3 : Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 1) := by
    rcases h1 with ⟨-,h1⟩ | ⟨-,h1 | h1⟩
    · exact h1
    · rcases h2 with ⟨-,h2⟩ | ⟨-,h2 | h2⟩ <;> · have := bad h1 h2; norm_num at this
    · rcases h2 with ⟨-,h2⟩ | ⟨-,h2 | h2⟩ <;> · have := bad h1 h2; norm_num at this
  have h3' : Tendsto (fun n => size ν b (x n) / size μ a (x n)) atTop (𝓝 1) := by
    have := h3.inv₀ one_ne_zero
    simpa using this
  refine ⟨h3,fun w c hw => ?_⟩
  have c1 := count_le (μ := μ) w c
  have c2 := count_le (μ := ν) w c
  have e1 (h : count μ w c = 1) : count ν w c = 1 := by
    rcases ratio_limit hμc hνc hl ha hμ hν hx hy hw h with ⟨h4,-⟩ | ⟨-,h4 | h4⟩
    · exact h4
    · exact absurd (tendsto_nhds_unique h3 h4) (by norm_num)
    · exact absurd (tendsto_nhds_unique h3 h4) (by norm_num)
  have e2 (h : count ν w c = 1) : count μ w c = 1 := by
    rcases ratio_limit hνc hμc hl ha' hν hμ hy hx hw h with ⟨h4,-⟩ | ⟨-,h4 | h4⟩
    · exact h4
    · exact absurd (tendsto_nhds_unique h3' h4) (by norm_num)
    · exact absurd (tendsto_nhds_unique h3' h4) (by norm_num)
  have e3 (h : count μ w c ≠ 0) := (same_width hμc hνc hl ha hμ hν hx hy hw h).1
  have e4 (h : count ν w c ≠ 0) := (same_width hνc hμc hl ha' hν hμ hy hx hw h).1
  omega

end MMSE.Symm
