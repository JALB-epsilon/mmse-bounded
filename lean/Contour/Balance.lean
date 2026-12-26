import Contour.Mirror
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Real
namespace MMSE.Symm
open SamplingLaw.CompactLaw
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {l : Filter ℝ}

open Low
variable {m n p q : ℕ} {w : ℂ}

/-! # Opposite-zero traces for general compact laws -/

theorem paired_periods [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (w : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝[≠] (0:ℂ),
      Vanish (fun s z => Q μ s z + Q (mirror μ) s z -
        (Q ν s z + Q (mirror ν) s z)) (t^2) w r := by
  let F : ℂ → ℂ → ℂ := fun s z => Q μ s z + Q (mirror μ) s z - (Q ν s z + Q (mirror ν) s z)
  let U := ({z | M μ z ≠ 0} ∩ {z | M (mirror μ) z ≠ 0}) ∩
    ({z | M ν z ≠ 0} ∩ {z | M (mirror ν) z ≠ 0})
  have he : (repr hμ).contrast (repr hν) = F := by
    funext s z
    change Q μ s z + Q μ s (-z) - (Q ν s z + Q ν s (-z)) = F s z
    simp only [F,mirror_Q]
  have hflat : Flat l F := he ▸ (repr hμ).contrast_flat (repr hν) hl ha
  have hev : ∀ s z, F s (-z) = F s z := he ▸ (repr hμ).contrast_even (repr hν)
  have hu : U ∈ codiscrete ℂ := inter_mem
    (inter_mem (regular hμ) (regular (mirror_compact hμ)))
    (inter_mem (regular hν) (regular (mirror_compact hν)))
  obtain ⟨⟨ho,hc⟩,hs⟩ := circles hu w
  have hreg : Primitive.Region F U :=
    ⟨ho, by simp [U], fun z hz =>
      ((q_analytic hμ hz.1.1).add (q_analytic (mirror_compact hμ) hz.1.2)).sub
      ((q_analytic hν hz.2.1).add (q_analytic (mirror_compact hν) hz.2.2))⟩
  filter_upwards [hs,self_mem_nhdsWithin] with r hr hp
  obtain ⟨δ,hδ,hv⟩ := hreg.small_periods hl hflat hev hc hp hr
  have ht : Tendsto (fun t : ℂ => t^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x:=(0:ℂ))).tendsto.pow 2 |>.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  filter_upwards [ht.eventually (closedBall_mem_nhds _ hδ),self_mem_nhdsWithin] with t ht' hne
  exact hv _ (by simpa [mem_closedBall] using ht') (pow_ne_zero 2 (show t ≠ 0 from hne))

theorem paired_trace [l.NeBot] (b : Branches μ w m) (d : Branches (mirror μ) w p)
    (c : Branches ν w n) (e : Branches (mirror ν) w q)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), b.trace t + d.trace t = c.trace t + e.trace t := by
  have hv := paired_periods b.ord.compact c.ord.compact hl ha w
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,⟨⟨hr,h⟩,hf,hg⟩,hi,hj⟩ :=
    (((hp.and hv).and (b.formula.and d.formula)).and (c.formula.and e.formula)).exists
  have hr' : 0 < r := hr
  filter_upwards [h,hf,hg,hi,hj] with t ht hb hd hc he
  unfold Vanish at ht
  simp only [mul_sub,mul_add] at ht
  have hsub := circleIntegral.integral_sub (hb.1.add hd.1) (hc.1.add he.1)
  simp only [Pi.add_apply] at hsub
  rw [hsub,
    circleIntegral.integral_add hb.1 hd.1, circleIntegral.integral_add hc.1 he.1] at ht
  have htr : period μ (t^2) w r + period (mirror μ) (t^2) w r =
      period ν (t^2) w r + period (mirror ν) (t^2) w r := sub_eq_zero.mp ht
  rw [hb.2,hd.2,hc.2,he.2,← mul_add,← mul_add] at htr
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)) htr

namespace Branches

theorem cancel_le (b : Branches μ w m) (c : Branches ν w n) (hw : w ≠ 0)
    (ht : ∀ᶠ t in 𝓝[≠] (0:ℂ), b.trace t + c.trace t = 0) : m ≤ n := by
  by_contra! hmn
  obtain ⟨a,ha,hb,hc⟩ := dominant hmn
  have hn := b.normalized hw ha hb
  have hu : Tendsto (fun r => b.scale a r * c.trace (ray w r)) atTop (𝓝 0) := by
    simp only [trace, Finset.mul_sum]
    have he : (∑ _d ∈ zeros n, (0:ℂ)) = 0 := by simp
    rw [← he]
    exact tendsto_finset_sum _ fun d hd => b.smaller c hw ha hd (hc d hd)
  have hv := (ray_punctured hw).eventually ht
  have hz : Tendsto (fun r => b.scale a r * b.trace (ray w r) +
      b.scale a r * c.trace (ray w r)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with r hr
    rw [← mul_add,hr,mul_zero]
  have he := tendsto_nhds_unique (hn.add hu) hz
  rw [add_zero] at he
  exact mul_ne_zero (pow_ne_zero _ hw) (b.slope_ne ha) he

omit [IsProbabilityMeasure μ] in
theorem trace_empty (b : Branches μ w 0) (t : ℂ) : b.trace t = 0 := by
  simp [trace,Finset.card_eq_zero.mp (zeros_card 0)]

end Branches
end MMSE.Symm
