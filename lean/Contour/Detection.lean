import Contour.Period
import Contour.NWEq
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Low
open scoped Real
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} {l : Filter ℝ}

/-! # From real low-signal data to a complex period equality -/

def Symmetric (μ : Measure ℝ) : Prop := μ.map (fun x => -x) = μ

def Agreement (μ ν : Measure ℝ) (l : Filter ℝ) : Prop :=
  ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s) / s^n) l (𝓝 0)

def repr (hμ : IsCompact μ.support) : SamplingLaw.Representation μ :=
  ⟨Q μ, formula (compact_int hμ (by fun_prop)), control hμ⟩

omit [IsProbabilityMeasure μ] in
lemma Symmetric.neg (h : Symmetric μ) (k : ℕ) (s z : ℂ) :
    moment μ k s (-z) = (-1:ℂ)^k * moment μ k s z := by
  unfold moment
  erw [← integral_const_mul]
  conv_lhs => rw [← show μ.map (fun x => -x) = μ from h, integral_map
    (by fun_prop) (Continuous.aestronglyMeasurable (by unfold SamplingLaw.CompactLaw.tilt; fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [SamplingLaw.CompactLaw.tilt, Complex.ofReal_neg, neg_mul, mul_neg,
    neg_neg, neg_sq]
  rw [show (-(x:ℂ))^k = (-1:ℂ)^k * (x:ℂ)^k by rw [← mul_pow, neg_one_mul]]
  ring

omit [IsProbabilityMeasure μ] in
lemma Symmetric.even_Q (h : Symmetric μ) (s z : ℂ) : Q μ s (-z) = Q μ s z := by
  simp [Q, h.neg]

lemma regular (hμ : IsCompact μ.support) : {z | M μ z ≠ 0} ∈ codiscrete ℂ := by
  have ha : AnalyticOnNhd ℂ (M μ) univ := fun z _ => M_entire hμ z
  exact ha.preimage_zero_mem_codiscrete (x:=0) (by simp)

theorem circles {U : Set ℂ} (hu : U ∈ codiscrete ℂ) (w : ℂ) :
    (IsOpen U ∧ IsPreconnected U) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, sphere w r ⊆ U := by
  obtain ⟨ho,hd⟩ := mem_codiscrete'.mp hu
  have hcnt := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  have hc := hcnt.isConnected_compl_of_one_lt_rank (by erw [Complex.rank_real_complex]; norm_num)
  rw [compl_compl] at hc
  have h : ∀ᶠ z in 𝓝[≠] w, z ∈ U := by
    simpa only [compl_compl] using disjoint_principal_right.mp (mem_codiscrete.mp hu w)
  obtain ⟨R,hR,hs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨⟨ho,hc.isPreconnected⟩,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  intro z hz
  have he := mem_sphere.mp hz
  exact hs (he.trans_lt hr.2) (dist_pos.mp (he.symm ▸ hr.1))

lemma q_analytic (hμ : IsCompact μ.support) {z : ℂ} (hz : M μ z ≠ 0) :
    AnalyticAt ℂ (Function.uncurry (Q μ)) (0,z) :=
  (analytic_moment hμ 2 _).sub
    (((analytic_moment hμ 1 _).pow 2).div (analytic_moment hμ 0 _) hz)

theorem vanishing [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h₁ : Symmetric μ) (h₂ : Symmetric ν)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (w : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝[≠] (0:ℂ),
      Vanish (fun s z => 2 * (Q μ s z - Q ν s z)) (t^2) w r := by
  let F : ℂ → ℂ → ℂ := fun s z => 2 * (Q μ s z - Q ν s z)
  let U := {z | M μ z ≠ 0} ∩ {z | M ν z ≠ 0}
  have he : (repr hμ).contrast (repr hν) = F := by
    funext s z
    change Q μ s z + Q μ s (-z) - (Q ν s z + Q ν s (-z)) = 2 * (Q μ s z - Q ν s z)
    rw [h₁.even_Q,h₂.even_Q]
    ring
  have hflat : Flat l F := he ▸ (repr hμ).contrast_flat (repr hν) hl ha
  have hev : ∀ s z, F s (-z) = F s z := he ▸ (repr hμ).contrast_even (repr hν)
  have hu : U ∈ codiscrete ℂ := inter_mem (regular hμ) (regular hν)
  obtain ⟨⟨ho,hc⟩,hs⟩ := circles hu w
  have hreg : Primitive.Region F U :=
    ⟨ho, by simp [U], fun z hz => analyticAt_const.mul
      ((q_analytic hμ hz.1).sub (q_analytic hν hz.2))⟩
  filter_upwards [hs,self_mem_nhdsWithin] with r hr hp
  obtain ⟨δ,hδ,hv⟩ := hreg.small_periods hl hflat hev hc hp hr
  have ht : Tendsto (fun t : ℂ => t^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x:=(0:ℂ))).tendsto.pow 2 |>.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  filter_upwards [ht.eventually (closedBall_mem_nhds _ hδ),self_mem_nhdsWithin] with t ht' hne
  exact hv _ (by simpa [mem_closedBall] using ht') (pow_ne_zero 2 (show t ≠ 0 from hne))

theorem same_trace [l.NeBot] (b : Branches μ w m) (c : Branches ν w n)
    (h₁ : Symmetric μ) (h₂ : Symmetric ν) (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), b.trace t = c.trace t := by
  have hv := vanishing b.ord.compact c.ord.compact h₁ h₂ hl ha w
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,⟨⟨hr,h⟩,hf⟩,hg⟩ := (((hp.and hv).and b.formula).and c.formula).exists
  have hr' : 0 < r := hr
  filter_upwards [h,hf,hg] with t ht hb hc
  have he : ∀ z, gauss (t^2) z * (2 * (Q μ (t^2) z - Q ν (t^2) z)) =
      2 * (gauss (t^2) z * Q μ (t^2) z - gauss (t^2) z * Q ν (t^2) z) :=
    fun z => by ring
  unfold Vanish at ht
  simp only [he] at ht
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub hb.1 hc.1] at ht
  have htr : period μ (t^2) w r = period ν (t^2) w r :=
    sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by norm_num))
  rw [hb.2, hc.2] at htr
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)) htr

end MMSE.Symm
