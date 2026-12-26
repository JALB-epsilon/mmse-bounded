import Contour.Exponential
import Contour.Mirror
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Real
namespace MMSE.Symm
open SamplingLaw.CompactLaw
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {l : Filter ℝ}

/-! # Equal zero multiplicities determine the centered probability law -/

def bary (μ : Measure ℝ) := ∫ x, x ∂μ

lemma moment_linear (μ : Measure ℝ) : moment μ 1 0 0 = (bary μ : ℂ) := by
  simp only [moment, SamplingLaw.CompactLaw.tilt,mul_zero,zero_mul,zero_div,sub_zero,
    Complex.exp_zero,pow_one,one_mul,bary]
  exact integral_ofReal

lemma centered_M (μ : Measure ℝ) (a : ℝ) (z : ℂ) :
    M (centered μ a) z = Complex.exp (-(a:ℂ)*z) * M μ z := by
  unfold M moment centered
  rw [integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by unfold SamplingLaw.CompactLaw.tilt; fun_prop))]
  erw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [SamplingLaw.CompactLaw.tilt, Complex.ofReal_sub, zero_mul, zero_div, sub_zero,
    pow_zero, mul_one, ← Complex.exp_add]
  congr 1
  ring

lemma mirror_bary (μ : Measure ℝ) : bary (mirror μ) = -bary μ := by
  rw [bary,mirror,integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop)),integral_neg]
  rfl

lemma Matching.slope (h : Matching μ ν) :
    deriv (ratio μ ν) 0 = (bary μ : ℂ) - bary ν := by
  have he : (fun z => ratio μ ν z * M ν z) = M μ := funext h.product
  have hl : HasDerivAt (M μ) (bary μ : ℂ) 0 := by
    rw [← moment_linear]
    exact moment_deriv h.left 0 0 0
  have hr : HasDerivAt (M ν) (bary ν : ℂ) 0 := by
    rw [← moment_linear]
    exact moment_deriv h.right 0 0 0
  have hp := ((h.local_form 0).1.differentiableAt.hasDerivAt.mul hr)
  change HasDerivAt (fun z => ratio μ ν z * M ν z) _ 0 at hp
  rw [he,M_zero,h.origin,mul_one,one_mul] at hp
  exact eq_sub_of_add_eq (hp.unique hl)

theorem Matching.centered_eq (h : Matching μ ν) :
    centered μ (bary μ) = centered ν (bary ν) := by
  apply Measure.ext_of_charFun
  funext t
  rw [characteristic,characteristic,centered_M,centered_M,← h.product,
    h.exp_ratio,h.slope,← mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem Matching.symmetry (h : Matching μ (mirror μ)) :
    Symmetric (centered μ (bary μ)) := by
  have he := h.centered_eq
  rw [mirror_bary] at he
  unfold Symmetric
  have hf (a : ℝ) : mirror (centered μ a) = centered (mirror μ) (-a) := by
    unfold mirror centered
    rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp
    ring
  exact (hf _).trans he.symm

end MMSE.Symm
