import Contour.Branches
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open scoped Real

/-! # A weighted logarithmic derivative identity on a circle -/

variable {r : ℝ} {S : Finset ℂ} {p f g A : ℂ → ℂ}

lemma log_factor {z : ℂ} (hg : Differentiable ℂ g)
    (he : ∀ z, f z = (∏ a ∈ S, (z-p a)) * g z)
    (hn : ∀ a ∈ S, z ≠ p a) (hgz : g z ≠ 0) :
    logDeriv f z = (∑ a ∈ S, (z-p a)⁻¹) + logDeriv g z := by
  have hp : ∀ a ∈ S, z - p a ≠ 0 := fun _ ha => sub_ne_zero.mpr (hn _ ha)
  have hd : Differentiable ℂ (fun u => ∏ a ∈ S, (u-p a)) :=
    Differentiable.fun_finset_prod fun a _ => differentiable_id.sub_const (p a)
  rw [funext he, logDeriv_mul (f:=fun u => ∏ a ∈ S, (u-p a)) z
    (Finset.prod_ne_zero_iff.mpr hp) hgz (hd z) (hg z),
    logDeriv_prod (f:=fun a u => u - p a) hp (fun _ _ => by fun_prop)]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  simp [logDeriv_apply]

lemma weighted_log (hr : 0 < r) (hg : Differentiable ℂ g) (hA : Differentiable ℂ A)
    (he : ∀ z, f z = (∏ a ∈ S, (z-p a)) * g z)
    (hn : ∀ a ∈ S, p a ∈ ball w r) (hgz : ∀ z ∈ closedBall w r, g z ≠ 0) :
    (∮ z in C(w,r), logDeriv f z * A z) =
      (2 * π * Complex.I) * ∑ a ∈ S, A (p a) := by
  let B : ℂ → ℂ → ℂ := fun a z => (z - p a)⁻¹ * A z
  have hB (a) (ha : a ∈ S) : CircleIntegrable (B a) w r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact ((continuous_id.sub (continuous_const (y:=p a))).continuousOn.inv₀
      (fun _ hz => sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz (hn a ha)))).mul
        hA.continuous.continuousOn
  have hdg : Differentiable ℂ (deriv g) := fun z =>
    (hg.analyticAt z).deriv.differentiableAt
  have hd : DifferentiableOn ℂ (fun z => logDeriv g z * A z) (closedBall w r) :=
    (hdg.differentiableOn.div hg.differentiableOn hgz).mul hA.differentiableOn
  have hc := hd.continuousOn.mono sphere_subset_closedBall
  have heq : EqOn (fun z => logDeriv f z * A z)
      (fun z => (∑ a ∈ S, B a z) + logDeriv g z * A z) (sphere w r) := by
    intro z hz
    dsimp only [B]
    rw [log_factor hg he (fun _ ha => sphere_disjoint_ball.ne_of_mem hz (hn _ ha))
      (hgz _ (sphere_subset_closedBall hz)), add_mul, Finset.sum_mul]
  rw [circleIntegral.integral_congr hr.le heq,
    circleIntegral.integral_add (CircleIntegrable.fun_sum _ hB) (hc.circleIntegrable hr.le),
    (hd.diffContOnCl_ball (Subset.refl _)).circleIntegral_eq_zero hr.le, add_zero,
    circleIntegral.integral_fun_sum hB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => hA.differentiableOn.circleIntegral_sub_inv_smul (hn a ha)

end MMSE.Symm
