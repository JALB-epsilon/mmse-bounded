import Contour.Law
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Real
namespace MMSE.Symm
open SamplingLaw.CompactLaw
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {l : Filter ℝ}

open scoped ComplexConjugate

/-! # Opposite orientations and imaginary zeros of a probability transform -/

def mirror (μ : Measure ℝ) := μ.map (fun x => -x)

instance : IsProbabilityMeasure (mirror μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

omit [IsProbabilityMeasure μ] in
lemma mirror_compact (hμ : IsCompact μ.support) : IsCompact (mirror μ).support := by
  have hc : Continuous (fun x : ℝ => -x) := by fun_prop
  have h := hμ.image hc
  apply h.of_isClosed_subset Measure.isClosed_support
  apply Measure.support_subset_of_isClosed h.isClosed
  exact (ae_map_iff hc.aemeasurable h.isClosed.measurableSet).mpr
    ((show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono (fun x hx => mem_image_of_mem _ hx))

omit [IsProbabilityMeasure μ] in
lemma mirror_moment (μ : Measure ℝ) (k : ℕ) (s z : ℂ) :
    moment (mirror μ) k s z = (-1:ℂ)^k * moment μ k s (-z) := by
  unfold moment mirror
  rw [integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by unfold SamplingLaw.CompactLaw.tilt; fun_prop))]
  erw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [SamplingLaw.CompactLaw.tilt, Complex.ofReal_neg, neg_mul, mul_neg, neg_sq]
  rw [show (-(x:ℂ))^k = (-1:ℂ)^k * (x:ℂ)^k by rw [← mul_pow, neg_one_mul]]
  ring

lemma mirror_M (μ : Measure ℝ) (z : ℂ) : M (mirror μ) z = M μ (-z) := by
  simp [M,mirror_moment]

lemma mirror_Q (μ : Measure ℝ) (s z : ℂ) : Q (mirror μ) s z = Q μ s (-z) := by
  simp [Q,mirror_moment]

lemma mirror_twice (μ : Measure ℝ) : mirror (mirror μ) = μ := by
  unfold mirror
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp

lemma star_moment (μ : Measure ℝ) (k : ℕ) (z : ℂ) :
    moment μ k 0 (conj z) = conj (moment μ k 0 z) := by
  unfold moment
  erw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [SamplingLaw.CompactLaw.tilt, ← Complex.exp_conj]

lemma imag_order_le (hμ : IsCompact μ.support) {z : ℂ} (hz : z.re = 0) :
    analyticOrderAt (M μ) z ≤ analyticOrderAt (M (mirror μ)) z := by
  have he : -z = conj z := by
    apply Complex.ext <;> simp [hz]
  have h := order_at hμ z
  rw [h.eq, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (M_entire (mirror_compact hμ) z)]
  intro i hi
  rw [iterated (mirror_compact hμ), mirror_moment, he, star_moment, h.low i hi, map_zero, mul_zero]

lemma imag_order (hμ : IsCompact μ.support) {z : ℂ} (hz : z.re = 0) :
    analyticOrderAt (M μ) z = analyticOrderAt (M (mirror μ)) z := by
  have hr := imag_order_le (mirror_compact hμ) hz
  rw [mirror_twice] at hr
  exact le_antisymm (imag_order_le hμ hz) hr

def Imaginary (μ : Measure ℝ) := ∀ z : ℂ, M μ z = 0 → z.re = 0

omit [IsProbabilityMeasure μ] in
lemma imag_away (h : Imaginary μ) {z : ℂ} (hz : z.re ≠ 0) :
    M μ z ≠ 0 ∧ M (mirror μ) z ≠ 0 := by
  rw [mirror_M]
  exact ⟨fun he => hz (h z he),fun he => hz (by simpa using h (-z) he)⟩

lemma imag_matching (hμ : IsCompact μ.support) (h : Imaginary μ) : Matching μ (mirror μ) := by
  refine ⟨hμ,mirror_compact hμ,fun z => ?_⟩
  by_cases hz : z.re = 0
  · exact imag_order hμ hz
  obtain ⟨h₁,h₂⟩ := imag_away h hz
  exact ((M_entire hμ z).analyticOrderAt_eq_zero.mpr h₁).trans
    ((M_entire (mirror_compact hμ) z).analyticOrderAt_eq_zero.mpr h₂).symm

end MMSE.Symm
