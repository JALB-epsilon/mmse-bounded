import Contour.Rigidity
import Contour.MMinimum
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Real
namespace MMSE.Symm
open SamplingLaw.CompactLaw
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {l : Filter ℝ}

/-! # Identification of symmetric compactly supported laws -/

omit [IsProbabilityMeasure μ] in
lemma characteristic (μ : Measure ℝ) (t : ℝ) : charFun μ t = M μ (t * Complex.I) := by
  rw [charFun_apply_real]
  unfold M moment
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [SamplingLaw.CompactLaw.tilt, zero_mul, zero_div, sub_zero, pow_zero, mul_one]
  congr 1
  ring

/-- Superpolynomial agreement along an arbitrary nontrivial right-hand filter
determines a symmetric probability measure with compact support. -/
theorem origin_identification [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h₁ : Symmetric μ) (h₂ : Symmetric ν) (hl : l ≤ 𝓝[>] 0) (h : Agreement μ ν l) :
    μ = ν := by
  have hm : Matching μ ν := ⟨hμ,hν,multiplicities hμ hν h₁ h₂ hl h⟩
  exact Measure.ext_of_charFun (funext fun t => by
    rw [characteristic, characteristic, hm.identical h₁ h₂])

def centered (μ : Measure ℝ) (a : ℝ) := μ.map (fun x => x-a)

instance (a : ℝ) : IsProbabilityMeasure (centered μ a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

omit [IsProbabilityMeasure μ] in
lemma center_compact (hμ : IsCompact μ.support) (a : ℝ) :
    IsCompact (centered μ a).support := by
  have hc : Continuous (fun x : ℝ => x-a) := by fun_prop
  have h := hμ.image hc
  apply h.of_isClosed_subset Measure.isClosed_support
  apply Measure.support_subset_of_isClosed h.isClosed
  exact (ae_map_iff hc.aemeasurable h.isClosed.measurableSet).mpr
    ((show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono (fun x hx => mem_image_of_mem _ hx))

omit [IsProbabilityMeasure μ] in
lemma centered_cost (a s y v : ℝ) :
    cost (centered μ a) s y v = cost μ s (y + √s*a) (v+a) := by
  unfold cost centered
  have hc : Continuous (fun x => K s x y) :=
    (K_cont s).comp (continuous_id.prodMk continuous_const)
  rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [K_eq,K_eq,show y - √s*(x-a) = y+√s*a-√s*x by ring,
    show x-a-v = x-(v+a) by ring]

theorem centered_mmse (hμ : IsCompact μ.support) (a s : ℝ) :
    mmse (centered μ a) s = mmse μ s := by
  have hi := compact_int (center_compact hμ a) (f:=fun x : ℝ => x^2) (by fun_prop)
  have hj := compact_int hμ (f:=fun x : ℝ => x^2) (by fun_prop)
  have he (y : ℝ) : risk (centered μ a) s y = risk μ s (y + √s*a) := by
    apply le_antisymm
    · have h := minimum hi s y (average μ s (y+√s*a) - a)
      rw [centered_cost, sub_add_cancel] at h
      exact h
    · unfold risk
      rw [centered_cost]
      exact minimum hj _ _ _
  unfold mmse
  simp only [he]
  exact integral_add_right_eq_self _ _

/-- The centers can be supplied directly or taken to be the two means. -/
theorem centered_identification [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    {a b : ℝ} (h₁ : Symmetric (centered μ a)) (h₂ : Symmetric (centered ν b))
    (hl : l ≤ 𝓝[>] 0) (h : Agreement μ ν l) :
    centered μ a = centered ν b := by
  refine origin_identification (center_compact hμ a) (center_compact hν b) h₁ h₂ hl ?_
  intro n
  simp only [centered_mmse hμ, centered_mmse hν]
  exact h n

theorem sequence_identification (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    {a b : ℝ} (h₁ : Symmetric (centered μ a)) (h₂ : Symmetric (centered ν b))
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop (𝓝 0))
    (h : ∀ n : ℕ, Tendsto (fun k => (mmse μ (s k) - mmse ν (s k)) / (s k)^n)
      atTop (𝓝 0)) :
    centered μ a = centered ν b :=
  centered_identification (l:=map s atTop) hμ hν h₁ h₂
    (show Tendsto s atTop (𝓝[>] 0) from tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hs⟩)
    (fun n => tendsto_map' (h n))

theorem exact_sequence (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    {a b : ℝ} (h₁ : Symmetric (centered μ a)) (h₂ : Symmetric (centered ν b))
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop (𝓝 0))
    (h : ∀ k, mmse μ (s k) = mmse ν (s k)) :
    centered μ a = centered ν b := by
  refine sequence_identification hμ hν h₁ h₂ hs ht fun n => ?_
  simp only [h, sub_self, zero_div]
  exact tendsto_const_nhds

end MMSE.Symm
