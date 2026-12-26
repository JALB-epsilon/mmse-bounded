import Match.Reduce

/-! The identification of compact laws, reduced to the statement on common indices. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

/-- Many common indices. -/
def Shared (P R : Measure ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ J : Finset ℤ, J.card = N ∧ ∀ j ∈ J,
    ∃ (z y : ℝ → ℂ) (C T₁ : ℝ), Common P R a b j j z y C T₁

/-- The statement on common indices. -/
def Coincide : Prop := ∀ (P R : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
  (K : ℝ) (a a' b b' : ℝ → ℝ), Framed P K a a' → Framed R K b b' → Shared P R a b → P = R

/-- Equality up to a shift and a reflection. -/
def Congruent (μ ν : Measure ℝ) : Prop :=
  ∃ s : ℝ, centered μ s = ν ∨ centered μ s = mirror ν

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K L s t : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma congruent_of (h : centered μ s = centered ν t ∨ centered μ s = mirror (centered ν t)) :
    Congruent μ ν := by
  rcases h with h | h
  · refine ⟨s-t,Or.inl ?_⟩
    have := congrArg (fun κ => centered κ (-t)) h
    simpa [centered_centered, sub_eq_add_neg] using this
  · refine ⟨s+t,Or.inr ?_⟩
    have := congrArg (fun κ => centered κ t) h
    simpa [centered_centered, mirror_centered] using this

/-- A compact law is a point mass or has opposite ends after a shift. -/
theorem normal_form (hμ : IsCompact μ.support) :
    (∃ x, μ = Measure.dirac x) ∨ ∃ s K, Ends (centered μ s) K := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  set A := sInf μ.support
  set B := sSup μ.support
  have hA : A ∈ μ.support := hμ.sInf_mem hne
  have hB : B ∈ μ.support := hμ.sSup_mem hne
  have hae : ∀ᵐ x ∂μ, A ≤ x ∧ x ≤ B := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact ⟨csInf_le hμ.bddBelow hx,le_csSup hμ.bddAbove hx⟩
  have hAB : A ≤ B := csInf_le hμ.bddBelow hB
  rcases hAB.eq_or_lt with he | hlt
  · left
    refine ⟨A,?_⟩
    have h1 : ∀ᵐ x ∂μ, x = A := hae.mono fun x hx => le_antisymm (hx.2.trans_eq he.symm) hx.1
    have h2 : μ.map (fun x => x) = μ.map fun _ => A := Measure.map_congr h1
    rw [Measure.map_id', Measure.map_const, measure_univ, one_smul] at h2
    exact h2
  · right
    have hpos {x : ℝ} (hx : x ∈ μ.support) {U : Set ℝ} (hU : U ∈ 𝓝 x) : 0 < μ U :=
      (Measure.mem_support_iff_forall x).mp hx U hU
    refine ⟨(A+B)/2,(B-A)/2,by linarith,?_,fun c hc => ?_,fun c hc => ?_⟩
    · refine (ae_map_iff (f := fun x : ℝ => x-(A+B)/2) (by fun_prop)
        (measurableSet_le (by fun_prop) (by fun_prop))).mpr (hae.mono fun x hx => ?_)
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [centered, Measure.map_apply (by fun_prop) measurableSet_Ioi]
      refine hpos hB ?_
      have h1 : (fun x : ℝ => x-(A+B)/2) ⁻¹' Ioi c = Ioi (c+(A+B)/2) := by
        ext x; simp
      rw [h1]
      exact Ioi_mem_nhds (by linarith)
    · rw [centered, Measure.map_apply (by fun_prop) measurableSet_Iio]
      refine hpos hA ?_
      have h1 : (fun x : ℝ => x-(A+B)/2) ⁻¹' Iio (-c) = Iio (-c+(A+B)/2) := by
        ext x; simp
      rw [h1]
      exact Iio_mem_nhds (by linarith)

lemma centered_agreement {l : Filter ℝ} (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : Agreement μ ν l) (s t : ℝ) : Agreement (centered μ s) (centered ν t) l := by
  intro n
  simp only [centered_mmse hμ, centered_mmse hν]
  exact h n

lemma dirac_ord (x : ℝ) (w : ℂ) : ord (Measure.dirac x) w = 0 := by
  have h1 : M (Measure.dirac x) w ≠ 0 := by
    unfold M moment
    rw [integral_dirac]
    unfold tilt
    simp [Complex.exp_ne_zero]
  have h2 : IsCompact (Measure.dirac x).support := compact_of_bound (K := |x|)
    ((ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))).mpr le_rfl)
  rw [ord, analyticOrderNatAt, (M_entire h2 w).analyticOrderAt_eq_zero.mpr h1]
  rfl

lemma mirror_dirac (x : ℝ) : mirror (Measure.dirac x) = Measure.dirac (-x) :=
  Measure.map_dirac' (f := fun x : ℝ => -x) (by fun_prop) x

/-- A law with opposite ends cannot agree with a point mass. -/
theorem ends_dirac {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : Ends μ K) (x : ℝ)
    (ha : Agreement μ (Measure.dirac x) l) : False := by
  obtain ⟨a,a',hf⟩ := exists_framed hμ
  have hd : IsCompact (Measure.dirac x).support := compact_of_bound (K := |x|)
    ((ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))).mpr le_rfl)
  have hord (w : ℂ) (hw : w ≠ 0) : ord μ w = ord (Measure.dirac x) w := by
    rw [dirac_ord]
    by_contra hne
    obtain ⟨c,hc⟩ : (zeros (ord μ w)).Nonempty := by
      rw [← Finset.card_pos, zeros_card]; omega
    have h1 := no_weights (ends_compact hμ) hd hl ha hf hw c (by
      rw [count_eq, mirror_dirac, dirac_ord, dirac_ord]
      simp [zeros])
    rw [count_eq, if_pos hc] at h1
    omega
  have h1 := (matching_of_ord (ends_compact hμ) hd hord).centered_eq
  set s := bary μ
  set t := bary (Measure.dirac x)
  have h2 : centered μ (s-t) = Measure.dirac x := by
    have := congrArg (fun κ => centered κ (-t)) h1
    simpa [centered_centered, sub_eq_add_neg] using this
  -- the two ends would be the same point
  have h3 : ∀ᵐ y ∂μ, y-(s-t) = x := by
    have h4 : ∀ᵐ y ∂(centered μ (s-t)), y = x := by
      rw [h2]
      exact (ae_dirac_iff (measurableSet_eq)).mpr rfl
    exact (ae_map_iff (f := fun y : ℝ => y-(s-t)) (by fun_prop) measurableSet_eq).mp h4
  obtain ⟨y,hy,hy'⟩ := exists_of_pos (hμ.end_right 0 hμ.pos) h3
  obtain ⟨u,hu,hu'⟩ := exists_of_pos (hμ.end_left 0 hμ.pos) h3
  have hy0 : 0 < y := hy
  have hu0 : u < -0 := hu
  linarith

/-- Laws with opposite ends. -/
theorem ends_ends (hC : Coincide) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : Ends μ K)
    (hν : Ends ν L) (ha : Agreement μ ν l) : μ = ν ∨ μ = mirror ν := by
  have hμc := ends_compact hμ
  have hνc := ends_compact hν
  obtain ⟨a,a',hfμ⟩ := exists_framed hμ
  obtain ⟨b,b',hfν⟩ := exists_framed hν
  by_cases h1 : ∀ w, w ≠ 0 → ord μ w = ord (mirror μ) w
  · have e1 := even_of_balanced hμ h1
    by_cases h2 : ∀ w, w ≠ 0 → ord ν w = ord (mirror ν) w
    · exact Or.inl (even_even e1 (even_of_balanced hν h2) hl ha hμ hν)
    · push_neg at h2
      obtain ⟨w,hw,hne⟩ := h2
      obtain ⟨c,hc⟩ := exists_single hne
      exact (even_absurd e1 hl ha ha.symm hfμ hfν hw hc).elim
  push_neg at h1
  obtain ⟨w₁,hw₁,hne₁⟩ := h1
  obtain ⟨c₁,hc₁⟩ := exists_single hne₁
  by_cases h2 : ∀ w, w ≠ 0 → ord ν w = ord (mirror ν) w
  · exact (even_absurd (even_of_balanced hν h2) hl ha.symm ha hfν hfμ hw₁ hc₁).elim
  push_neg at h2
  obtain ⟨w₂,hw₂,hne₂⟩ := h2
  obtain ⟨c₂,hc₂⟩ := exists_single hne₂
  obtain ⟨x,hx,hy⟩ := exists_times hfμ hfν
  have hcount : Counted μ ν := ⟨hμc,hνc,
    (same_count hμc hνc hl ha ha.symm hfμ hfν hx hy hw₁ hw₂ hc₁ hc₂).2⟩
  have hK : K = L := (same_width hμc hνc hl ha hfμ hfν hx hy hw₁
    (by rw [hc₁]; exact one_ne_zero)).2
  by_cases hfin : {w | w ≠ 0 ∧ ord μ w ≠ ord (mirror μ) w}.Finite
  · obtain ⟨w₀,hw₀⟩ : ∃ w₀, M μ w₀ = 0 := by
      by_contra! hcon
      have h3 (w : ℂ) : ord μ w = 0 := by
        rw [ord, analyticOrderNatAt, (M_entire hμc w).analyticOrderAt_eq_zero.mpr (hcon w)]
        rfl
      rw [ord_mirror, h3, h3] at hne₁
      exact hne₁ rfl
    rcases hcount.finite hl ha hfin hw₀ with h3 | h3
    · exact Or.inl (ends_centered hμ hν h3.centered_eq).1
    · exact Or.inr (ends_centered hμ (ends_mirror hν) h3.centered_eq).1
  · obtain ⟨σ,τ,V,c,hV,hS⟩ := hcount.infinite hl ha hfin
    have hside {κ : Measure ℝ} (hκ : Ends κ K) (σ : Bool) : Ends (side κ σ) K := by
      cases σ
      · exact ends_mirror hκ
      · exact hκ
    subst hK
    obtain ⟨p,p',hp⟩ := exists_framed (hside hμ σ)
    obtain ⟨q,q',hq⟩ := exists_framed (hside hν τ)
    have h3 := hC _ _ K p p' q q' hp hq (hS.common hV hp hq)
    have h4 (h5 : mirror μ = mirror ν) : μ = ν := by
      have := congrArg mirror h5
      rwa [mirror_twice, mirror_twice] at this
    cases σ <;> cases τ <;> simp only [side] at h3
    · exact Or.inl (h4 h3)
    · refine Or.inr ?_
      rw [← h3, mirror_twice]
    · exact Or.inr h3
    · exact Or.inl h3

/-- **Compact laws are determined by their mean squared errors**, given the statement on common
indices. -/
theorem identification (hC : Coincide) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (ha : Agreement μ ν l) :
    Congruent μ ν := by
  rcases normal_form hμ with ⟨x,rfl⟩ | ⟨s,K,h1⟩
  · rcases normal_form hν with ⟨y,rfl⟩ | ⟨t,L,h2⟩
    · refine ⟨x-y,Or.inl ?_⟩
      rw [centered, Measure.map_dirac' (by fun_prop), sub_sub_cancel]
    · refine (ends_dirac hl h2 x ?_).elim
      have := centered_agreement hν hμ ha.symm t 0
      rwa [centered_zero] at this
  · rcases normal_form hν with ⟨y,rfl⟩ | ⟨t,L,h2⟩
    · refine (ends_dirac hl h1 y ?_).elim
      have := centered_agreement hμ hν ha s 0
      rwa [centered_zero] at this
    · exact congruent_of (ends_ends hC hl h1 h2 (centered_agreement hμ hν ha s t))

end MMSE.Symm
