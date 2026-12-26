import Contour.Factor
import Contour.Residue

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Low
open scoped Real

/-! # Local Gaussian periods as sums over the Hermite branches -/

def term (μ : Measure ℝ) (s z : ℂ) := gauss s z * moment μ 1 s z

def period (μ : Measure ℝ) (s w : ℂ) (r : ℝ) :=
  ∮ z in C(w,r), gauss s z * Q μ s z

lemma weighted_diff (hμ : IsCompact μ.support) (k : ℕ) (s : ℂ) :
    Differentiable ℂ (fun z => gauss s z * moment μ k s z) := by
  have hw : Differentiable ℂ (gauss s) := by unfold gauss; fun_prop
  exact hw.mul fun z => (entire hμ k s z).differentiableAt

lemma Q_cont {s : ℂ} {r : ℝ} (hμ : IsCompact μ.support)
    (hn : ∀ z ∈ sphere w r, moment μ 0 s z ≠ 0) :
    ContinuousOn (fun z => gauss s z * Q μ s z) (sphere w r) := by
  have hc (k : ℕ) : Continuous (moment μ k s) :=
    continuous_iff_continuousAt.mpr fun z => (entire hμ k s z).continuousAt
  unfold Q
  exact (show Continuous (gauss s) by unfold gauss; fun_prop).continuousOn.mul
    ((hc 2).continuousOn.sub (((hc 1).pow 2).continuousOn.div (hc 0).continuousOn hn))

namespace Branches

variable (b : Branches μ w m)
def trace (t : ℂ) := ∑ a ∈ zeros m, term μ (t^2) (b.point t a)

lemma period_eq {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (he : ∀ z, moment μ 0 (t^2) z = b.divisor t z * g z)
    (hn : ∀ a ∈ zeros m, b.point t a ∈ ball w r)
    (hgz : ∀ z ∈ closedBall w r, g z ≠ 0) :
    CircleIntegrable (fun z => gauss (t^2) z * Q μ (t^2) z) w r ∧
      period μ (t^2) w r = -(2 * π * Complex.I) * b.trace t := by
  have hμ := b.ord.compact
  have hz : ∀ z ∈ sphere w r, moment μ 0 (t^2) z ≠ 0 := by
    intro z hh
    rw [he]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ ha =>
      sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hh (hn _ ha))) (hgz _ (sphere_subset_closedBall hh))
  have ht : Differentiable ℂ (term μ (t^2)) := weighted_diff hμ 1 _
  have ha := weighted_log (p:=b.point t) (S:=zeros m) hr hg ht he hn hgz
  have hd : Differentiable ℂ (moment μ 1 (t^2)) :=
    fun z => (entire hμ 1 _ z).differentiableAt
  have hlog : logDeriv (moment μ 0 (t^2)) = fun z => moment μ 1 (t^2) z / moment μ 0 (t^2) z := by
    funext z
    rw [logDeriv_apply, (moment_deriv hμ 0 _ _).deriv]
  have hc : ContinuousOn (fun z => logDeriv (moment μ 0 (t^2)) z * term μ (t^2) z)
      (sphere w r) := by
    rw [hlog]
    have he' : Continuous (moment μ 0 (t^2)) :=
      continuous_iff_continuousAt.mpr fun z => (entire hμ 0 _ z).continuousAt
    exact (hd.continuous.continuousOn.div he'.continuousOn hz).mul ht.continuous.continuousOn
  have hb := weighted_diff hμ 2 (t^2)
  have hsub := circleIntegral.integral_sub (c:=w) (hb.continuous.continuousOn.circleIntegrable hr.le)
    (hc.circleIntegrable hr.le)
  rw [hb.diffContOnCl.circleIntegral_eq_zero hr.le, ha, zero_sub, ← neg_mul] at hsub
  refine ⟨(Q_cont hμ hz).circleIntegrable hr.le, Eq.trans ?_ hsub⟩
  apply circleIntegral.integral_congr hr.le
  intro z _
  simp only [hlog, term, Q, div_eq_mul_inv]
  ring

theorem formula :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝[≠] (0:ℂ),
      CircleIntegrable (fun z => gauss (t^2) z * Q μ (t^2) z) w r ∧
      period μ (t^2) w r = -(2 * π * Complex.I) * b.trace t := by
  filter_upwards [b.factor, self_mem_nhdsWithin] with r hf hr
  filter_upwards [hf, (b.inside hr).filter_mono nhdsWithin_le_nhds] with t h ht
  obtain ⟨g,hg,he,hgz⟩ := h
  exact b.period_eq hr hg he ht hgz

end Branches
end MMSE.Symm
