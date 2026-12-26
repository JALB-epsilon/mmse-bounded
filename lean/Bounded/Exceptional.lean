import Bounded.Hurwitz
import Mathlib.Topology.ClusterPt

/-! The times in a compact interval at which zeros in a disc can collide are finite in number. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ t₀ t₁ : ℝ}

/-- A finite product describes the zeros of `G`, with a bounded logarithmic derivative left. -/
def Represented (G : ℂ → ℂ) (c : ℂ) (ρ : ℝ) (N : ℕ) (b : ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), n ≤ N ∧ DifferentiableOn ℂ h (ball c ρ) ∧
    (∀ z ∈ ball c ρ, G z = (∏ i, (z - p i)) * h z) ∧ (∀ z ∈ ball c ρ, h z ≠ 0) ∧
    ∀ z ∈ ball c ρ, ‖logDeriv h z‖ ≤ b

/-- There is a circle without zeros at any radius range. -/
theorem Represented.exists_radius {G : ℂ → ℂ} {ρ b : ℝ} {N : ℕ} (hG : Represented G c ρ N b)
    (h1 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ ρ) :
    ∃ R ∈ Ioo ρ₁ ρ₂, ∀ z ∈ sphere c R, G z ≠ 0 := by
  obtain ⟨n, p, h, -, -, heq, hne, -⟩ := hG
  obtain ⟨R, hR, hRp⟩ := ((Ioo_infinite h1).diff (finite_range fun i ↦ dist (p i) c)).nonempty
  refine ⟨R, hR, fun z hz h0 ↦ ?_⟩
  have hzb : z ∈ ball c ρ := by rw [mem_ball, mem_sphere.mp hz]; linarith [hR.2]
  rw [heq z hzb, mul_eq_zero, or_iff_left (hne z hzb), Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := h0
  refine hRp ⟨i, ?_⟩
  dsimp only
  rw [← sub_eq_zero.mp hi]
  exact mem_sphere.mp hz

/-- A time at which all zeros in some disc of radius in the given range continue alone. -/
def Regular (g : ℂ → ℂ → ℂ) (c : ℂ) (ρ₁ ρ₂ t : ℝ) : Prop :=
  ∃ R ∈ Ioo ρ₁ ρ₂, (∀ z ∈ sphere c R, g t z ≠ 0) ∧
    ∀ᶠ s : ℂ in 𝓝 (t : ℂ), distinctZeros g c R s = distinctZeros g c R t

theorem tendsto_ofReal_punctured (t : ℝ) : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hs h ↦ hs (Complex.ofReal_injective h)⟩

theorem finite_irregular (hg : Joint g I (ball c ρ₂)) (hI : IsOpen I) (h0 : 0 ≤ ρ₁)
    (hsub : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I)
    (hR : ∀ t ∈ Icc t₀ t₁, ∃ R ∈ Ioo ρ₁ ρ₂, ∀ z ∈ sphere c R, g t z ≠ 0) :
    {t ∈ Icc t₀ t₁ | ¬Regular g c ρ₁ ρ₂ t}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    fun _ h ↦ h.1
  rw [accPt_iff_frequently_nhdsNE] at hacc
  obtain ⟨R, hRm, hs⟩ := hR t ht
  have hU : closedBall c R ⊆ ball c ρ₂ := closedBall_subset_ball hRm.2
  have hR0 : 0 < R := h0.trans_lt hRm.1
  obtain ⟨d, hd⟩ := hg.eventually_distinct hI isOpen_ball hR0 hU (hsub t ht) hs
  have h1 := (eventually_nhdsNE_eventually_nhds_iff.mpr hd).and hd
  have h2 := (hg.eventually_ne hI isOpen_ball hU (hsub t ht) hs).filter_mono
    (nhdsWithin_le_nhds (s := {(t : ℂ)}ᶜ))
  refine hacc ((tendsto_ofReal_punctured t).eventually (h1.and h2) |>.mono fun s hs' hbad ↦ ?_)
  exact hbad.2 ⟨R, hRm, hs'.2, hs'.1.1.mono fun u hu ↦ hu.trans hs'.1.2.symm⟩

end MMSE.Bounded
