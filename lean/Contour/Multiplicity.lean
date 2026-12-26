import Contour.Detection
import Contour.Ray

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Low
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} {l : Filter ℝ}

/-! # Low-signal agreement determines every zero with multiplicity -/

namespace Branches
variable (b : Branches μ w m) (c : Branches ν w n)

def scale (a : ℂ) (r : ℝ) :=
  (r:ℂ)^(m-1) / gauss ((ray w r)^2) (b.point (ray w r) a)

lemma leading (ha : a ∈ zeros m) :
    Tendsto (fun r => b.scale a r *
      term μ ((ray w r)^2) (b.point (ray w r) a)) atTop
      (𝓝 (w^(m-1) * profile μ w 1 (m-1) 0 a)) := by
  refine (((b.slope_limit ha).comp (ray_limit w)).const_mul (w^(m-1))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have hg : gauss ((ray w r)^2) (b.point (ray w r) a) ≠ 0 := Complex.exp_ne_zero _
  simp only [scale, term, b.slope_eq ha, Function.comp_apply]
  rw [← mul_assoc, div_mul_cancel₀ _ hg, ← mul_assoc, ← mul_pow,
    show (r:ℂ) * ray w r = w from mul_div_cancel₀ _ hr']

omit [IsProbabilityMeasure μ] in
lemma smaller (hw : w ≠ 0) (ha : a ∈ zeros m) {d : ℂ} (hd : d ∈ zeros n)
    (had : a.re < d.re) :
    Tendsto (fun r => b.scale a r *
      term ν ((ray w r)^2) (c.point (ray w r) d)) atTop (𝓝 0) := by
  have hr := ratio_negligible hw (b.limit _ ha) (c.limit _ hd) had (m-1)
  have ht : Tendsto (fun r => ((ray w r)^2, c.point (ray w r) d)) atTop (𝓝 (0,w)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),Function.comp_def] using
      ((ray_limit w).pow 2).prodMk_nhds ((c.point_limit hd).comp (ray_limit w))
  have h := hr.mul ((analytic_moment c.ord.compact 1 (0,w)).continuousAt.tendsto.comp ht)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with r
  simp only [scale, term, point, Function.comp_def, Function.uncurry_apply_pair]
  ring

lemma normalized (hw : w ≠ 0) (ha : a ∈ zeros m)
    (hf : ∀ d ∈ zeros m, d ≠ a → a.re < d.re) :
    Tendsto (fun r => b.scale a r * b.trace (ray w r)) atTop
      (𝓝 (w^(m-1) * profile μ w 1 (m-1) 0 a)) := by
  let F : ℂ → ℝ → ℂ := fun d r =>
    b.scale a r * term μ ((ray w r)^2) (b.point (ray w r) d)
  have hrest : Tendsto (fun r => ∑ d ∈ (zeros m).erase a, F d r) atTop (𝓝 0) := by
    have he : (∑ _d ∈ (zeros m).erase a, (0:ℂ)) = 0 := by simp
    rw [← he]
    refine tendsto_finset_sum _ fun d hd => ?_
    obtain ⟨hne,hd'⟩ := Finset.mem_erase.mp hd
    exact b.smaller b hw ha hd' (hf d hd' hne)
  have h := (b.leading ha).add hrest
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [trace, Finset.mul_sum]
  exact Finset.add_sum_erase _ (fun d => F d r) ha

include b c in
theorem le [l.NeBot] (hw : w ≠ 0) (h₁ : Symmetric μ) (h₂ : Symmetric ν)
    (hl : l ≤ 𝓝[>] 0) (h : Agreement μ ν l) : m ≤ n := by
  by_contra! hmn
  obtain ⟨a,ha,hb,hc⟩ := dominant hmn
  have hn := b.normalized hw ha hb
  have hu : Tendsto (fun r => b.scale a r * c.trace (ray w r)) atTop (𝓝 0) := by
    simp only [trace, Finset.mul_sum]
    have he : (∑ _d ∈ zeros n, (0:ℂ)) = 0 := by simp
    rw [← he]
    exact tendsto_finset_sum _ fun d hd => b.smaller c hw ha hd (hc d hd)
  have hv := (ray_punctured hw).eventually (same_trace b c h₁ h₂ hl h)
  have he := tendsto_nhds_unique hn (hu.congr' (hv.mono fun r hr => congrArg (b.scale a r * ·) hr.symm))
  exact mul_ne_zero (pow_ne_zero _ hw) (b.slope_ne ha) he

end Branches

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma Agreement.symm (h : Agreement μ ν l) : Agreement ν μ l := by
  intro i
  simpa only [← neg_div,neg_sub,neg_zero] using (h i).neg

theorem multiplicities [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h₁ : Symmetric μ) (h₂ : Symmetric ν) (hl : l ≤ 𝓝[>] 0) (h : Agreement μ ν l) (w : ℂ) :
    analyticOrderAt (M μ) w = analyticOrderAt (M ν) w := by
  by_cases hw : w = 0
  · subst w
    rw [(M_entire hμ 0).analyticOrderAt_eq_zero.mpr (by simp),
      (M_entire hν 0).analyticOrderAt_eq_zero.mpr (by simp)]
  obtain ⟨b⟩ := (order_at hμ w).branches
  obtain ⟨c⟩ := (order_at hν w).branches
  have he := Nat.le_antisymm (b.le c hw h₁ h₂ hl h) (c.le b hw h₂ h₁ hl h.symm)
  rw [b.ord.eq, c.ord.eq, he]

end MMSE.Symm
