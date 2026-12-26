import Contour.Branches

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

/-! # Exhaustion of a cluster by the selected roots -/

namespace Branches
variable (b : Branches μ w m)

lemma quotient_limit {z : ℂ} (hz : z ≠ w) :
    Tendsto (fun q : ℂ × ℂ => moment μ 0 (q.1^2) q.2 / b.divisor q.1 q.2)
      (𝓝 (0,z)) (𝓝 (M μ z / (z-w)^m)) := by
  have ht : Tendsto (fun q : ℂ × ℂ => (q.1^2,q.2)) (𝓝 (0,z)) (𝓝 (0,z)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (show Continuous (fun q : ℂ × ℂ => (q.1^2,q.2)) by fun_prop).tendsto (0,z)
  have hf : Tendsto (fun q : ℂ × ℂ => moment μ 0 (q.1^2) q.2) (𝓝 (0,z)) (𝓝 (M μ z)) :=
    by simpa only [Function.comp_def, Function.uncurry_apply_pair, M] using
      (analytic_moment b.ord.compact 0 (0,z)).continuousAt.tendsto.comp ht
  simpa only [Pi.div_apply] using hf.div (b.div_limit z) (pow_ne_zero _ (sub_ne_zero.mpr hz))

lemma boundary :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝 (0:ℂ),
      ∀ z ∈ sphere w r, ‖moment μ 0 (t^2) z / b.divisor t z - A‖ < ‖A‖/2 := by
  obtain ⟨g,hg,hw,he⟩ := b.ord.factor
  have hh : ∀ᶠ z in 𝓝 w, ‖g z - g w‖ < ‖g w‖/2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (hg.continuousAt.tendsto.eventually (ball_mem_nhds _ (half_pos (norm_pos_iff.mpr hw))))
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (he.and hh)
  refine ⟨g w,hw,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  apply (isCompact_sphere w r).eventually_forall_of_forall_eventually
  intro z hz
  have hd := mem_sphere.mp hz
  have hne : z ≠ w := dist_pos.mp (hd.symm ▸ hr.1)
  have hz' := h (hd.trans_lt hr.2)
  have hu : M μ z / (z-w)^m = g z := by
    rw [hz'.1, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]
  exact (((b.quotient_limit hne).sub tendsto_const_nhds).norm.eventually_lt
    tendsto_const_nhds (by rw [hu]; exact hz'.2))

lemma factor :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ (∀ z, moment μ 0 (t^2) z = b.divisor t z * g z) ∧
        ∀ z ∈ closedBall w r, g z ≠ 0 := by
  obtain ⟨A,hA,h⟩ := b.boundary
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ a ∈ zeros m, moment μ 0 (t^2) (b.point t a) = 0 :=
    (zeros m).eventually_all.mpr b.root
  filter_upwards [h, self_mem_nhdsWithin] with r hb hr
  have hr' : 0 < r := hr
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, b.inj, he.filter_mono nhdsWithin_le_nhds,
    (b.inside hr').filter_mono nhdsWithin_le_nhds] with t ht hi ht' hmem
  obtain ⟨g,hg,hg'⟩ := divide_out
    (fun z => (entire b.ord.compact 0 (t^2) z).differentiableAt)
    (zeros m) (b.point t) hi ht'
  change ∀ z, moment μ 0 (t^2) z = b.divisor t z * g z at hg'
  refine ⟨g,hg,hg',fun z hz hz' => ?_⟩
  have hle : ∀ y ∈ frontier (ball w r), ‖g y - A‖ ≤ ‖A‖/2 := by
    rw [frontier_ball w hr'.ne']
    intro y hy
    have hne : b.divisor t y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hI =>
      sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hy (hmem _ hI))
    have hlt := ht y hy
    rw [hg', mul_div_cancel_left₀ _ hne] at hlt
    exact hlt.le
  have hu := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.sub_const A).diffContOnCl hle (show z ∈ closure (ball w r) by rwa [closure_ball w hr'.ne'])
  simp only [hz', zero_sub, norm_neg] at hu
  linarith [norm_pos_iff.mpr hA]

lemma exhausted :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝[≠] (0:ℂ),
      ∀ z ∈ closedBall w r, moment μ 0 (t^2) z = 0 ↔ ∃ a ∈ zeros m, z = b.point t a := by
  filter_upwards [b.factor] with r hr
  filter_upwards [hr] with t ht
  obtain ⟨g,_,he,hn⟩ := ht
  intro z hz
  rw [he, mul_eq_zero, or_iff_left (hn z hz), divisor, Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero]

end Branches
end MMSE.Symm
