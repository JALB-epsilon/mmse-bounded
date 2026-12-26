import Match.Shift

/-! Laws whose zeros are balanced: equations with equal terms. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K L : ℝ} {a a' b b' : ℝ → ℝ} {x : ℕ → ℝ} {w c : ℂ} {t₀ : ℝ}

omit [IsProbabilityMeasure μ] in
lemma count_eq (w c : ℂ) : count μ w c =
    (if c ∈ zeros (ord μ w) then 1 else 0) + if c ∈ zeros (ord (mirror μ) w) then 1 else 0 := by
  classical
  unfold count
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
  exact congrArg₂ _ (if_congr Iff.rfl rfl rfl) (if_congr Iff.rfl rfl rfl)

omit [IsProbabilityMeasure μ] in
/-- The number of weights at a point. -/
lemma count_sum (w : ℂ) {S : Finset ℂ} (h1 : zeros (ord μ w) ⊆ S)
    (h2 : zeros (ord (mirror μ) w) ⊆ S) :
    ∑ c ∈ S, count μ w c = ord μ w + ord (mirror μ) w := by
  classical
  simp only [count_eq]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr h1, Finset.inter_eq_right.mpr h2, Finset.sum_const, Finset.sum_const,
    zeros_card, zeros_card, smul_eq_mul, mul_one, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure μ] in
/-- At an unbalanced point there is an equation with a single weight of the law. -/
lemma exists_single (h : ord μ w ≠ ord (mirror μ) w) : ∃ c, count μ w c = 1 := by
  classical
  by_contra! hc
  have h1 : zeros (ord μ w) = zeros (ord (mirror μ) w) := by
    ext c
    have h2 := hc c
    rw [count_eq] at h2
    by_cases h3 : c ∈ zeros (ord μ w) <;> by_cases h4 : c ∈ zeros (ord (mirror μ) w) <;>
      simp_all
  have h2 := congrArg Finset.card h1
  rw [zeros_card, zeros_card] at h2
  exact h h2

omit [IsProbabilityMeasure μ] in
lemma single_ne (h : count μ w c = 1) : ord μ w ≠ ord (mirror μ) w := by
  intro h1
  rw [count_eq, h1] at h
  split_ifs at h <;> omega

/-- A law with balanced zeros is even. -/
theorem even_of_balanced (h : Ends μ K) (hb : ∀ w, w ≠ 0 → ord μ w = ord (mirror μ) w) :
    mirror μ = μ :=
  mirror_eq h (matching_of_ord (ends_compact h) (mirror_compact (ends_compact h)) hb)

/-- The equation at a point when the first law is even. -/
theorem even_point {l : Filter ℝ} [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (hs : mirror μ = μ) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (hw : w ≠ 0)
    (hc : c ∈ zeros (ord μ w)) :
    ∃ (t₀ : ℝ) (z : ℝ → ℂ) (Y : {σ // Present ν w c σ} → ℝ → ℂ),
      ContinuousOn z (Ici t₀) ∧ (∀ T, t₀ ≤ T → heat μ T (z T) = 0) ∧ Late ν w c t₀ Y ∧
        ∀ T, t₀ < T → 2 * weight μ T (z T) =
          ∑ σ : {σ // Present ν w c σ}, sg σ * weight ν T (Y σ T) := by
  classical
  have hp : Present μ w c true := hc
  obtain ⟨d,hd⟩ : ∃ d : Branches (mirror μ) w (ord μ w), ∀ a t,
      d.part a t = (leaf hμ w true).part a t := by
    rw [hs]
    exact ⟨leaf hμ w true, fun _ _ => rfl⟩
  let ρ : Unit ⊕ {σ // Present ν w c σ} → Measure ℝ := Sum.elim (fun _ => μ) fun _ => ν
  have hρ (i) : IsProbabilityMeasure (ρ i) := by
    rcases i with i | i <;> (simp only [ρ, Sum.elim_inl, Sum.elim_inr]; infer_instance)
  obtain ⟨t₀,Z,h0,h1,h2,h3,h4⟩ := late (κ := Unit) (ρ := ρ)
    (z := Sum.elim (fun _ => germ hμ w c true) fun σ => germ hν w c σ)
    (A := fun _ => Sum.elim (fun _ => 2) fun σ => -sg σ) (E := fun _ _ => 0)
    (fun i => by rcases i with i | i; exacts [hμ, hν])
    (fun i => by rcases i with i | i; exacts [germ_analytic hμ hp, germ_analytic hν i.2])
    (fun i => by rcases i with i | i; exacts [germ_zero hμ hp, germ_zero hν i.2])
    (fun _ => by
      filter_upwards [single_root (leaf hμ w true) d (leaf hν w true)
        (leaf hν w false) hw hl ha c] with t ht
      have h9 := (congrArg (fun y => (leaf hμ w true).part c t + y) (hd c t)).symm.trans
        (ht.trans (part_sum hν w c t))
      have h8 : (leaf hμ w true).part c t = term μ (t^2) (germ hμ w c true t) := by
        rw [Branches.part_of_mem _ hp, germ, sg, one_mul]
        rfl
      rw [h8] at h9
      simp only [zero_mul, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, ρ, Finset.univ_unique, Finset.sum_singleton]
      rw [← h9]
      ring)
  refine ⟨t₀, Z (Sum.inl ()), fun σ => Z (Sum.inr σ), h1 _, h2 (Sum.inl ()),
    ⟨fun σ => h1 _, fun σ => h2 (Sum.inr σ),
      fun σ τ h => h4 (Sum.inr σ) (Sum.inr τ) rfl (germ_apart hν hw σ τ h)⟩, fun T hT => ?_⟩
  have h5 := h3 () T hT
  simp only [zero_mul, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, ρ, Finset.univ_unique, Finset.sum_singleton] at h5
  exact add_neg_eq_zero.mp h5

/-- If the first law is even and the second one is not, each equation of the second law has at most
one weight. -/
theorem even_ratio {l : Filter ℝ} [l.NeBot] (hμc : IsCompact μ.support)
    (hνc : IsCompact ν.support) (hs : mirror μ = μ) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l)
    (hμ : Framed μ K a a') (hν : Framed ν L b b') (hx : Times μ a x) (hy : Times ν b x)
    (hw : w ≠ 0) (hc : c ∈ zeros (ord μ w)) :
    (count ν w c = 1 ∧ Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 (1/2))) ∨
      (count ν w c = 2 ∧ (Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 1) ∨
        Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 0))) := by
  have := hμ.zero_right; have := hμ.zero_left
  obtain ⟨t₀,z,Y,hz,hz0,hY,h⟩ := even_point hμc hνc hs hl ha hw hc
  obtain ⟨j,C,T₁,hj⟩ := hμ.follows z t₀ hz hz0
  have h1 := (hj.tendsto_scaled hμ.balance hx.top hx.small).norm
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I, one_mul] at h1
  have h2 := hY.side hν hy
  set s' := fun n => ‖∑ σ : {σ // Present ν w c σ}, sg σ * weight ν (x n) (Y σ (x n))‖ /
    size ν b (x n) with hs'
  have h3 : ∀ᶠ n in atTop, size μ a (x n) * (2 * ‖scaled μ a z (x n)‖) =
      size ν b (x n) * s' n := by
    filter_upwards [hx.top.eventually_gt_atTop t₀, hμ.size_pos hx.top, hν.size_pos hx.top]
      with n e1 e2 e3
    rw [hs', mul_div_cancel₀ _ e3.ne', ← h _ e1, norm_mul, Complex.norm_ofNat, scaled, norm_div,
      Complex.norm_real]
    have e4 : ‖Balance.bigB (posHalf μ) (negHalf μ) a (x n)‖ = size μ a (x n) :=
      Real.norm_of_nonneg e2.le
    rw [e4]
    field_simp
  have key {r : ℝ} (h4 : Tendsto s' atTop (𝓝 r)) :
      Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 (r/2)) := by
    have h5 := h4.div (h1.const_mul 2) (by norm_num)
    rw [mul_one] at h5
    refine h5.congr' ?_
    filter_upwards [h3, h1.eventually (lt_mem_nhds one_pos), hν.size_pos hx.top] with n e1 e2 e3
    rw [Pi.div_apply, div_eq_div_iff (mul_pos two_pos e2).ne' e3.ne', mul_comm, ← e1]
  have h0 : count ν w c ≠ 0 := by
    intro h0
    rw [h0] at h2
    cases h2 with
    | zero h2 =>
      obtain ⟨n,e1,e2,e3,e4⟩ := (h2.and (h3.and ((h1.eventually (lt_mem_nhds one_pos)).and
        (hμ.size_pos hx.top)))).exists
      rw [e1, mul_zero] at e2
      exact (mul_pos e4 (mul_pos two_pos e3)).ne' e2
  generalize hk : count ν w c = k at h2 h0
  cases h2 with
  | zero h4 => exact absurd rfl h0
  | one h4 => exact Or.inl ⟨rfl,key h4⟩
  | two h4 => exact Or.inr ⟨rfl,Or.inl (by simpa using key h4)⟩
  | small h4 h5 => exact Or.inr ⟨rfl,Or.inr (by simpa using key h4)⟩

/-- An even law cannot agree with a law that has an unbalanced zero. -/
theorem even_absurd {l : Filter ℝ} [l.NeBot] (hs : mirror μ = μ) (hl : l ≤ 𝓝[>] 0)
    (ha : Agreement μ ν l) (ha' : Agreement ν μ l) (hμ : Framed μ K a a') (hν : Framed ν L b b')
    (hw : w ≠ 0) (hc : count ν w c = 1) : False := by
  have hμc := ends_compact hμ.ends
  have hνc := ends_compact hν.ends
  obtain ⟨x,hx,hy⟩ := exists_times hμ hν
  have hcount (v e : ℂ) : count μ v e = 0 ∨ e ∈ zeros (ord μ v) := by
    by_cases h : e ∈ zeros (ord μ v)
    · exact Or.inr h
    · refine Or.inl ?_
      rw [count_eq, hs, if_neg h]
  have hne {v e : ℂ} (hv : v ≠ 0) (h : count ν v e ≠ 0) : e ∈ zeros (ord μ v) :=
    (hcount v e).resolve_left (same_width hνc hμc hl ha' hν hμ hy hx hv h).1
  have hhalf : Tendsto (fun n => size μ a (x n) / size ν b (x n)) atTop (𝓝 (1/2)) := by
    rcases even_ratio hμc hνc hs hl ha hμ hν hx hy hw (hne hw (by rw [hc]; exact one_ne_zero))
      with ⟨-,h⟩ | ⟨h,-⟩
    · exact h
    · omega
  have hone {v e : ℂ} (hv : v ≠ 0) (he : e ∈ zeros (ord μ v)) : count ν v e = 1 := by
    rcases even_ratio hμc hνc hs hl ha hμ hν hx hy hv he with ⟨h,-⟩ | ⟨-,h | h⟩
    · exact h
    · exact absurd (tendsto_nhds_unique hhalf h) (by norm_num)
    · exact absurd (tendsto_nhds_unique hhalf h) (by norm_num)
  have hord (v : ℂ) (hv : v ≠ 0) : ord μ v = ord (pair ν) v := by
    have h1 : ord (pair ν) v = ord ν v + ord (mirror ν) v := by
      rw [ord, analyticOrderNatAt, pair_order hνc]
      rfl
    have h2 : ∑ e ∈ zeros (ord μ v), count ν v e = ord ν v + ord (mirror ν) v := by
      refine count_sum v (fun e he => hne hv ?_) fun e he => hne hv ?_
      · rw [count_eq, if_pos he]; omega
      · rw [count_eq, if_pos he]; omega
    rw [h1, ← h2, Finset.sum_congr rfl fun e he => hone hv he, Finset.sum_const, zeros_card,
      smul_eq_mul, mul_one]
  have hK := (same_width hνc hμc hl ha' hν hμ hy hx hw (by rw [hc]; exact one_ne_zero)).2
  have hm := matching_of_ord hμc (ends_compact (pair_ends hν.ends)) hord
  have h1 := (ends_centered hμ.ends (pair_ends hν.ends) hm.centered_eq).2
  have := hν.ends.pos
  linarith

/-- Two even laws that agree are equal. -/
theorem even_even {l : Filter ℝ} [l.NeBot] (hs : mirror μ = μ) (hs' : mirror ν = ν)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (hμ : Ends μ K) (hν : Ends ν L) : μ = ν :=
  origin_identification (ends_compact hμ) (ends_compact hν) hs hs' hl ha

end MMSE.Symm
