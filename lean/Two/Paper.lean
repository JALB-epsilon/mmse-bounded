import Two.Final

/-! Two statements in the form in which the article gives them: the laws are congruent or have
infinitely many common indices, and laws with infinitely many common indices are equal. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace MMSE.Article
open Symm SamplingLaw.CompactLaw Low Bounded.Tilt

/-- The common indices of two laws. -/
def indices (P R : Measure ℝ) (a b : ℝ → ℝ) : Set ℤ :=
  {j | ∃ (z y : ℝ → ℂ) (C T₁ : ℝ), Common P R a b j j z y C T₁}

theorem infinite_of_shared {P R : Measure ℝ} {a b : ℝ → ℝ} (h : Shared P R a b) :
    (indices P R a b).Infinite := by
  intro hf
  obtain ⟨J, hJ, hc⟩ := h (hf.toFinset.card + 1)
  have : J ⊆ hf.toFinset := fun j hj ↦ hf.mem_toFinset.mpr (hc j hj)
  have := Finset.card_le_card this
  omega

theorem shared_of_infinite {P R : Measure ℝ} {a b : ℝ → ℝ} (h : (indices P R a b).Infinite) :
    Shared P R a b := by
  intro N
  obtain ⟨J, hJ, hN⟩ := h.exists_subset_card_eq N
  exact ⟨J, hN, fun j hj ↦ hJ hj⟩

/-- Laws with the same two ends and infinitely many common indices are equal. -/
theorem coincide {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}
    {a a' b b' : ℝ → ℝ} (hP : Framed P K a a') (hR : Framed R K b b')
    (h : (indices P R a b).Infinite) : P = R :=
  Two.coincide P R K a a' b b' hP hR (shared_of_infinite h)

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K L : ℝ}

/-- The second case: opposite ends and infinitely many common indices, for suitable orientations. -/
def Joined (μ ν : Measure ℝ) : Prop := ∃ (K : ℝ) (σ τ : Bool) (a a' b b' : ℝ → ℝ),
  Framed (side μ σ) K a a' ∧ Framed (side ν τ) K b b' ∧ (indices (side μ σ) (side ν τ) a b).Infinite

theorem ends_matching {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : Ends μ K)
    (hν : Ends ν L) (ha : Agreement μ ν l) : (μ = ν ∨ μ = mirror ν) ∨ Joined μ ν := by
  have hμc := ends_compact hμ
  have hνc := ends_compact hν
  obtain ⟨a,a',hfμ⟩ := exists_framed hμ
  obtain ⟨b,b',hfν⟩ := exists_framed hν
  by_cases h1 : ∀ w, w ≠ 0 → ord μ w = ord (mirror μ) w
  · have e1 := even_of_balanced hμ h1
    by_cases h2 : ∀ w, w ≠ 0 → ord ν w = ord (mirror ν) w
    · exact Or.inl (Or.inl (even_even e1 (even_of_balanced hν h2) hl ha hμ hν))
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
    · exact Or.inl (Or.inl (ends_centered hμ hν h3.centered_eq).1)
    · exact Or.inl (Or.inr (ends_centered hμ (ends_mirror hν) h3.centered_eq).1)
  · obtain ⟨σ,τ,V,c,hV,hS⟩ := hcount.infinite hl ha hfin
    have hside {κ : Measure ℝ} (hκ : Ends κ K) (σ : Bool) : Ends (side κ σ) K := by
      cases σ
      · exact ends_mirror hκ
      · exact hκ
    subst hK
    obtain ⟨p,p',hp⟩ := exists_framed (hside hμ σ)
    obtain ⟨q,q',hq⟩ := exists_framed (hside hν τ)
    exact Or.inr ⟨K, σ, τ, p, p', q, q', hp, hq, infinite_of_shared (hS.common hV hp hq)⟩

/-- **The matching of the indices.** Two compact laws whose errors agree to infinite order are
congruent, or they have opposite ends and infinitely many common indices after shifts and
reflections. -/
theorem matching {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : IsCompact μ.support)
    (hν : IsCompact ν.support) (ha : Agreement μ ν l) :
    Congruent μ ν ∨ ∃ s t : ℝ, Joined (centered μ s) (centered ν t) := by
  rcases normal_form hμ with ⟨x,rfl⟩ | ⟨s,K,h1⟩
  · rcases normal_form hν with ⟨y,rfl⟩ | ⟨t,L,h2⟩
    · refine Or.inl ⟨x-y,Or.inl ?_⟩
      rw [centered, Measure.map_dirac' (by fun_prop), sub_sub_cancel]
    · refine (ends_dirac hl h2 x ?_).elim
      have := centered_agreement hν hμ ha.symm t 0
      rwa [centered_zero] at this
  · rcases normal_form hν with ⟨y,rfl⟩ | ⟨t,L,h2⟩
    · refine (ends_dirac hl h1 y ?_).elim
      have := centered_agreement hμ hν ha s 0
      rwa [centered_zero] at this
    · rcases ends_matching hl h1 h2 (centered_agreement hμ hν ha s t) with h | h
      · exact Or.inl (congruent_of h)
      · exact Or.inr ⟨s,t,h⟩

end MMSE.Article
