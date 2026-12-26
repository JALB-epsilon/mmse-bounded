import Contour.Balance
import Bounded.FlowLaw

/-! The branches at a zero of the transform are holomorphic, and the contour identity holds
separately for every root of the Hermite polynomial. -/

noncomputable section
open MeasureTheory Metric Set Filter Polynomial
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

lemma Order.profile_time (h : Order μ w m) (x : ℂ) :
    Differentiable ℂ (fun t => profile μ w 0 m t x) := by
  have hc : Continuous (fun t => profile μ w 0 m t x) :=
    (profile_cont h.compact w 0 m).comp (f := fun t : ℂ => (t,x)) (by fun_prop)
  have ha : ∀ t ≠ 0, DifferentiableAt ℂ (fun t => profile μ w 0 m t x) t := by
    intro t ht
    have h1 : DifferentiableAt ℂ (fun t : ℂ => moment μ 0 (t^2) (w+t*x) / t^m) t := by
      refine DifferentiableAt.div ?_ (by fun_prop) (pow_ne_zero _ ht)
      exact ((analytic_moment h.compact 0 (t^2,w+t*x)).differentiableAt).comp t
        (f := fun t : ℂ => (t^2,w+t*x)) (by fun_prop)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with u hu
    rw [h.expand0, mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      hc.continuousAt).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with t ht using ha t ht
  · exact ha t ht

lemma Order.joint (h : Order μ w m) :
    Bounded.Joint (fun t x => profile μ w 0 m t x) univ univ := by
  refine ⟨(profile_cont h.compact w 0 m).continuousOn, fun x _ => (h.profile_time x).differentiableOn,
    fun t _ => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have : (profile μ w 0 m 0) = fun x => moment μ (0+m) 0 w * ((H m).eval x / m.factorial) :=
      funext fun x => profile_zero μ w 0 m x
    rw [this]
    exact (((H m).differentiable.div_const _).const_mul _).differentiableOn
  · exact (h.profile_diff ht).differentiableOn

lemma Order.profile_slope (h : Order μ w m) (ha : a ∈ zeros m) :
    profile μ w 0 m 0 a = 0 ∧ deriv (profile μ w 0 m 0) a ≠ 0 := by
  have he : (profile μ w 0 m 0) = fun x => moment μ (0+m) 0 w * ((H m).eval x / m.factorial) :=
    funext fun x => profile_zero μ w 0 m x
  have hz := mem_zeros.mp ha
  have hd : HasDerivAt (profile μ w 0 m 0)
      (moment μ (0+m) 0 w * ((derivative (H m)).eval a / m.factorial)) a := by
    rw [he]
    exact (((H m).hasDerivAt a).div_const _).const_mul _
  refine ⟨by rw [he]; simp [hz], ?_⟩
  rw [hd.deriv, zero_add]
  exact mul_ne_zero h.high (div_ne_zero (simple hz) (by exact_mod_cast m.factorial_ne_zero))

namespace Branches

/-- The normalized position of a branch is holomorphic at the origin. -/
theorem analytic (b : Branches μ w m) (ha : a ∈ zeros m) : AnalyticAt ℂ (b.x a) 0 := by
  obtain ⟨h0,h1⟩ := b.ord.profile_slope ha
  obtain ⟨R,ρ,c,hR,hρ,-,hd,hc0,hc⟩ := b.ord.joint.exists_holomorphic isOpen_univ isOpen_univ
    (mem_univ 0) (mem_univ a) h0 h1
  have h2 : AnalyticAt ℂ c 0 := hd.analyticAt (ball_mem_nhds _ hρ)
  refine h2.congr ?_
  filter_upwards [b.root a ha, (b.limit a ha).eventually (ball_mem_nhds _ hR),
    ball_mem_nhds _ hρ] with t h3 h4 h5
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hc0]
    exact (eq_of_tendsto_nhds (b.limit a ha)).symm
  · refine (((hc t h5).2 _ (ball_subset_closedBall h4)).mp ?_).symm
    have h6 := b.ord.expand0 t (b.x a t)
    rw [h3] at h6
    exact (mul_eq_zero.mp h6.symm).resolve_left (pow_ne_zero _ ht)

end Branches
end MMSE.Symm
