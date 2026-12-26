import Contour.Jensen

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Real InnerProductSpace
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {R : ℝ}

/-! # The entire, nowhere-zero quotient of two transforms -/

def ratio (μ ν : Measure ℝ) (z : ℂ) :=
  limUnder (𝓝[≠] z) (fun u => M μ u / M ν u)

structure Matching (μ ν : Measure ℝ) : Prop where
  left : IsCompact μ.support
  right : IsCompact ν.support
  eq : ∀ z : ℂ, analyticOrderAt (M μ) z = analyticOrderAt (M ν) z

local instance : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal

namespace Matching
variable (h : Matching μ ν)
include h

lemma value {z : ℂ} (hz : M ν z ≠ 0) : ratio μ ν z = M μ z / M ν z :=
  (((M_entire h.left z).continuousAt.tendsto.div (M_entire h.right z).continuousAt.tendsto
    hz).mono_left nhdsWithin_le_nhds).limUnder_eq

lemma origin : ratio μ ν 0 = 1 := by rw [h.value (by simp), M_zero, M_zero, div_one]

lemma local_form (z : ℂ) :
    AnalyticAt ℂ (ratio μ ν) z ∧ ratio μ ν z ≠ 0 := by
  let n := analyticOrderNatAt (M ν) z
  have hν : Order ν z n := order_at h.right z
  have hμ : Order μ z n := ⟨h.left,(h.eq z).trans hν.eq⟩
  obtain ⟨f,hf,hf0,hf'⟩ := hμ.factor
  obtain ⟨g,hg,hg0,hg'⟩ := hν.factor
  have he : ∀ᶠ u in 𝓝[≠] z, M μ u / M ν u = f u / g u := by
    filter_upwards [hf'.filter_mono nhdsWithin_le_nhds, hg'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hv hne
    rw [hu,hv, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr (show u ≠ z from hne)))]
  have hl : Tendsto (fun u => M μ u / M ν u) (𝓝[≠] z) (𝓝 (f z / g z)) :=
    ((hf.continuousAt.tendsto.div hg.continuousAt.tendsto hg0).mono_left
      nhdsWithin_le_nhds).congr' (he.mono fun u hu => hu.symm)
  have hval : ratio μ ν z = f z / g z := hl.limUnder_eq
  refine ⟨(hf.div hg hg0).congr ?_, hval ▸ div_ne_zero hf0 hg0⟩
  have hne : ∀ᶠ u in 𝓝[≠] z, M ν u ≠ 0 :=
    (M_entire h.right z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hzero => not_top h.right z (analyticOrderAt_eq_top.mpr hzero))
  filter_upwards [eventually_nhdsWithin_iff.mp (he.and hne)] with u hu
  by_cases heq : u = z
  · subst u
    exact hval.symm
  exact (hu heq).1.symm.trans (h.value (hu heq).2).symm

lemma harmonic : HarmonicOnNhd (fun z => log ‖ratio μ ν z‖) univ := fun z _ =>
  (h.local_form z).1.harmonicAt_log_norm (h.local_form z).2

lemma logarithmic_average (hr : 1 ≤ R) :
    circleAverage (fun z => |log ‖ratio μ ν z‖|) 0 R =
    circleAverage (fun z => |log ‖M μ z‖ - log ‖M ν z‖|) 0 R := by
  refine circleAverage_congr_codiscreteWithin ?_ (by linarith)
  apply EventuallyEq.filter_mono _ (codiscreteWithin.mono (subset_univ _))
  filter_upwards [regular h.left, regular h.right] with z h1 h2
  rw [h.value h2, norm_div, log_div (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]

lemma linear_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ R ≥ 1,
      circleAverage (fun z => |log ‖ratio μ ν z‖|) 0 R ≤ B * R := by
  obtain ⟨B,hB,hb⟩ := M_bound h.left
  obtain ⟨C,hC,hc⟩ := M_bound h.right
  have ha : AnalyticOnNhd ℂ (M μ) univ := fun _ _ => M_entire h.left _
  have hd : AnalyticOnNhd ℂ (M ν) univ := fun _ _ => M_entire h.right _
  refine ⟨2*B+2*C,by linarith,fun R hr => ?_⟩
  have hi : CircleIntegrable (fun z => log ‖M μ z‖) 0 R :=
    circleIntegrable_log_norm_meromorphicOn (ha.mono (subset_univ _)).meromorphicOn
  have hj : CircleIntegrable (fun z => log ‖M ν z‖) 0 R :=
    circleIntegrable_log_norm_meromorphicOn (hd.mono (subset_univ _)).meromorphicOn
  rw [h.logarithmic_average hr,add_mul]
  have hs : CircleIntegrable (fun z => |log ‖M μ z‖ - log ‖M ν z‖|) 0 R := by
    simp only [sub_eq_add_neg]
    exact (hi.add hj.neg).abs
  refine (circleAverage_mono hs (hi.abs.add hj.abs) (fun z _ => abs_sub _ _)).trans ?_
  rw [circleAverage_add hi.abs hj.abs]
  exact add_le_add (abs_mean ha M_zero hB hb hr) (abs_mean hd M_zero hC hc hr)

end Matching
end MMSE.Symm
