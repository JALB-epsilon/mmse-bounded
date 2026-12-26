import Contour.Poisson
import Contour.Quotient

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Real InnerProductSpace
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {R : ℝ} {u : ℂ → ℝ}

local instance : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal

set_option backward.isDefEq.respectTransparency false

/-! # A direct uniqueness argument for even transforms of exponential type -/

lemma pair_bound (hu : HarmonicOnNhd u univ) (hR : 2*‖w‖ < R) :
    |u w + u (-w) - 2*u 0| ≤ (16*‖w‖^2 / R^2) * circleAverage (fun z => |u z|) 0 R := by
  have h1 : ‖w‖ < R := by linarith [norm_nonneg w]
  have h2 : ‖-w‖ < R := by simpa using h1
  have hp : 0 < R := (norm_nonneg _).trans_lt h1
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun z =>
    (hu z trivial).1.continuousAt
  let G := fun z => (poissonKernel 0 w z + poissonKernel 0 (-w) z - 2) * u z
  have hi : CircleIntegrable G 0 R :=
    ((((kernel_cont h1).add (kernel_cont h2)).sub continuousOn_const).mul
      hc.continuousOn).circleIntegrable hp.le
  have hj : CircleIntegrable (fun z => |u z|) 0 R :=
    (hc.continuousOn.circleIntegrable hp.le).abs
  have he : (16*‖w‖^2 / R^2) * circleAverage (fun z => |u z|) 0 R =
      circleAverage (fun z => (16*‖w‖^2 / R^2) • |u z|) 0 R := by
    rw [circleAverage_fun_smul, smul_eq_mul]
  rw [← pair_mean hu hR, he]
  refine abs_circleAverage_le_circleAverage_abs.trans
    (circleAverage_mono hi.abs hj.const_fun_smul ?_)
  intro z hz
  rw [abs_of_pos hp] at hz
  change |G z| ≤ _ • |u z|
  unfold G
  rw [abs_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (kernel_size hR hz) (abs_nonneg _)

theorem pair_zero (hu : HarmonicOnNhd u univ) (w : ℂ)
    (h : ∃ B : ℝ, 0 < B ∧ ∀ R ≥ 1, circleAverage (fun z => |u z|) 0 R ≤ B * R) :
    u w + u (-w) - 2*u 0 = 0 := by
  obtain ⟨B,_,hB⟩ := h
  have ht : Tendsto (fun R : ℝ => (16*‖w‖^2*B)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (2*‖w‖), eventually_ge_atTop 1] with R hR h1
  have hp : 0 < R := by linarith
  refine (pair_bound hu hR).trans ?_
  calc
    _ ≤ (16*‖w‖^2/R^2)*(B*R) := mul_le_mul_of_nonneg_left (hB R h1) (by positivity)
    _ = _ := by field_simp

omit [IsProbabilityMeasure μ] in
lemma Symmetric.even_M (h : Symmetric μ) (z : ℂ) : M μ (-z) = M μ z := by
  simpa [M] using h.neg 0 0 z

namespace Matching
variable (h : Matching μ ν)
include h

lemma product (z : ℂ) : ratio μ ν z * M ν z = M μ z := by
  by_cases hz : M ν z = 0
  · have hf : M μ z = 0 := by
      by_contra hne
      exact (M_entire h.right z).analyticOrderAt_eq_zero.mp
        ((h.eq z).symm.trans ((M_entire h.left z).analyticOrderAt_eq_zero.mpr hne)) hz
    rw [hz, mul_zero, hf]
  rw [h.value hz, div_mul_cancel₀ _ hz]

lemma even (h₁ : Symmetric μ) (h₂ : Symmetric ν) (z : ℂ) :
    ratio μ ν (-z) = ratio μ ν z := by
  have hg : AnalyticOnNhd ℂ (ratio μ ν) univ := fun x _ => (h.local_form x).1
  have hf : AnalyticOnNhd ℂ (fun x => ratio μ ν (-x)) univ := fun x _ =>
    (h.local_form (-x)).1.comp' analyticAt_id.neg
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ (0:ℂ))
    ?_ (mem_univ z)
  filter_upwards [(M_entire h.right 0).continuousAt.tendsto.eventually_ne
    (show M ν 0 ≠ 0 by simp)] with u hu
  have hn : M ν (-u) ≠ 0 := by rwa [h₂.even_M]
  rw [h.value hn, h.value hu, h₁.even_M, h₂.even_M]

theorem identical (h₁ : Symmetric μ) (h₂ : Symmetric ν) : M μ = M ν := by
  have hm (z : ℂ) : ‖ratio μ ν z‖ = 1 := by
    have hp := pair_zero h.harmonic z h.linear_bound
    rw [h.even h₁ h₂, h.origin, norm_one, log_one] at hp
    exact eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (h.local_form z).2) (by linarith)
  have hd : Differentiable ℂ (ratio μ ν) := fun z => (h.local_form z).1.differentiableAt
  have hb : Bornology.IsBounded (range (ratio μ ν)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hm z).le
  funext z
  rw [← h.product z, hd.apply_eq_apply_of_bounded hb z 0, h.origin, one_mul]

end Matching
end MMSE.Symm
