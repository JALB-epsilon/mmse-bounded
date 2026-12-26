import Contour.Analytic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The contour identity holds separately for every root of the Hermite polynomials. -/

noncomputable section
open MeasureTheory Metric Set Filter Polynomial
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low

/-- Exponentials with different real rates in `1/t` are independent over germs. -/
theorem separate {w : ℂ} (hw : w ≠ 0) {C : ℂ → ℂ → ℂ} (S : Finset ℂ) :
    (∀ a ∈ S, a.im = 0) → (∀ a ∈ S, AnalyticAt ℂ (C a) 0) →
    (∀ᶠ t in 𝓝[≠] (0:ℂ), ∑ a ∈ S, Complex.exp (-(w*a/t)) * C a t = 0) →
    ∀ a ∈ S, ∀ᶠ t in 𝓝 (0:ℂ), C a t = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hre hC h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image Complex.re hne
    have hlt : ∀ c ∈ S.erase a, a.re < c.re := by
      intro c hc
      obtain ⟨hca,hcS⟩ := Finset.mem_erase.mp hc
      refine lt_of_le_of_ne (hmin c hcS) fun he => hca ?_
      exact Complex.ext he.symm ((hre c hcS).trans (hre a ha).symm)
    -- the smallest rate dominates, so its coefficient vanishes
    have hzero : ∀ᶠ t in 𝓝 (0:ℂ), C a t = 0 := by
      by_contra hcon
      obtain ⟨k,g,hg,hg0,he⟩ := (hC a ha).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hcon
      have hr := ray_limit w
      have h1 : Tendsto (fun r => g (ray w r)) atTop (𝓝 (g 0)) := hg.continuousAt.tendsto.comp hr
      have h2 : Tendsto (fun r : ℝ => -∑ c ∈ S.erase a,
          ((r:ℂ)/w)^k * Complex.exp ((a-c)*r) * C c (ray w r)) atTop (𝓝 0) := by
        have : (0:ℂ) = -∑ _c ∈ S.erase a, (0:ℂ) := by simp
        rw [this]
        refine (tendsto_finset_sum _ fun c hc => ?_).neg
        have h3 : Tendsto (fun r => C c (ray w r)) atTop (𝓝 (C c 0)) :=
          ((hC c (Finset.mem_of_mem_erase hc)).continuousAt.tendsto).comp hr
        have h4 : Tendsto (fun r : ℝ => ((r:ℂ)/w)^k * Complex.exp ((a-c)*r)) atTop (𝓝 0) := by
          have h5 : Tendsto (fun r : ℝ => (r:ℂ)^k * Complex.exp ((a-c)*r)) atTop (𝓝 0) :=
            ray_expo (f := fun _ => a-c) tendsto_const_nhds
              (by rw [Complex.sub_re]; linarith [hlt c hc]) k
          have h6 := h5.const_mul ((w^k)⁻¹)
          rw [mul_zero] at h6
          refine h6.congr fun r => ?_
          rw [div_pow]
          ring
        simpa using h4.mul h3
      refine hg0 (tendsto_nhds_unique h1 (h2.congr' ?_))
      filter_upwards [(ray_punctured hw).eventually h, hr.eventually he, eventually_gt_atTop 0]
        with r h3 h4 hr0
      have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      rw [← Finset.add_sum_erase _ _ ha] at h3
      have hx (c : ℂ) : w*c/ray w r = c*r := by
        unfold ray
        field_simp
      simp only [hx] at h3
      rw [h4, sub_zero, smul_eq_mul] at h3
      have h5 : ∑ c ∈ S.erase a, ((r:ℂ)/w)^k * Complex.exp ((a-c)*r) * C c (ray w r) =
          ((r:ℂ)/w)^k * Complex.exp (a*r) *
            ∑ c ∈ S.erase a, Complex.exp (-(c*r)) * C c (ray w r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [show (a-c)*(r:ℂ) = a*r + -(c*r) by ring, Complex.exp_add]
        ring
      have h6 : Complex.exp (a*r) * Complex.exp (-(a*r)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have h7 : ((r:ℂ)/w)^k * (ray w r)^k = 1 := by
        rw [← mul_pow]
        unfold ray
        rw [div_mul_div_cancel₀ hw, div_self hr', one_pow]
      rw [h5, eq_neg_of_add_eq_zero_right h3]
      linear_combination (g (ray w r)) * h7 + (((r:ℂ)/w)^k * (ray w r)^k * g (ray w r)) * h6
    have hrest := ih (S.erase a) (Finset.erase_ssubset ha)
      (fun c hc => hre c (Finset.mem_of_mem_erase hc))
      (fun c hc => hC c (Finset.mem_of_mem_erase hc)) (by
        filter_upwards [h, hzero.filter_mono nhdsWithin_le_nhds] with t h1 h2
        rw [← Finset.add_sum_erase _ _ ha, h2, mul_zero, zero_add] at h1
        exact h1)
    intro c hc
    by_cases hca : c = a
    · rw [hca]
      exact hzero
    · exact hrest c (Finset.mem_erase.mpr ⟨hca,hc⟩)

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {m n p q : ℕ} {w t a : ℂ} {l : Filter ℝ}

namespace Branches

/-- One term without its exponential factors. -/
def coef (b : Branches μ w m) (a t : ℂ) : ℂ :=
  Complex.exp (-(w * dslope (b.x a) 0 t)) * Complex.exp (-(b.x a t)^2/2) *
    moment μ 1 (t^2) (b.point t a)

omit [IsProbabilityMeasure μ] in
lemma x_zero (b : Branches μ w m) (ha : a ∈ zeros m) : b.x a 0 = a :=
  eq_of_tendsto_nhds (b.limit a ha)

lemma coef_analytic (b : Branches μ w m) (ha : a ∈ zeros m) : AnalyticAt ℂ (b.coef a) 0 := by
  have hx := b.analytic ha
  have hd : AnalyticAt ℂ (dslope (b.x a) 0) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at hx ⊢
    obtain ⟨r,hr,hball⟩ := eventually_nhds_iff_ball.mp hx
    have h1 : DifferentiableOn ℂ (dslope (b.x a) 0) (ball 0 r) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr fun z hz =>
        (hball z hz).differentiableWithinAt
    filter_upwards [ball_mem_nhds _ hr] with z hz
    exact h1.differentiableAt (isOpen_ball.mem_nhds hz)
  have hp : AnalyticAt ℂ (fun t => b.point t a) 0 := by
    unfold point
    exact analyticAt_const.add (analyticAt_id.mul hx)
  have hm : AnalyticAt ℂ (fun t => moment μ 1 (t^2) (b.point t a)) 0 :=
    (analytic_moment b.ord.compact 1 ((0:ℂ)^2,b.point 0 a)).comp'
      (f := fun t : ℂ => (t^2,b.point t a)) ((analyticAt_id.pow 2).prod hp)
  exact (((analyticAt_const.mul hd).neg.cexp).mul (((hx.pow 2).neg.div_const).cexp)).mul hm

omit [IsProbabilityMeasure μ] in
lemma term_eq (b : Branches μ w m) (ha : a ∈ zeros m) (ht : t ≠ 0) :
    term μ (t^2) (b.point t a) =
      Complex.exp (-(w^2)/(2*t^2)) * (Complex.exp (-(w*a/t)) * b.coef a t) := by
  have hx : b.x a t = a + t * dslope (b.x a) 0 t := by
    have := sub_smul_dslope (b.x a) 0 t
    rw [sub_zero, smul_eq_mul, b.x_zero ha] at this
    rw [this]
    ring
  unfold term coef gauss
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  unfold point
  rw [hx]
  field_simp
  ring

/-- A term when the root is present, and zero otherwise. -/
def part (b : Branches μ w m) (a t : ℂ) : ℂ := by
  classical
  exact if a ∈ zeros m then term μ (t^2) (b.point t a) else 0

omit [IsProbabilityMeasure μ] in
lemma part_of_mem (b : Branches μ w m) (ha : a ∈ zeros m) :
    b.part a t = term μ (t^2) (b.point t a) := if_pos ha

omit [IsProbabilityMeasure μ] in
lemma part_of_notMem (b : Branches μ w m) (ha : a ∉ zeros m) : b.part a t = 0 := if_neg ha

end Branches

/-- The contour identity at one root. -/
theorem single_root [l.NeBot] (b : Branches μ w m) (d : Branches (mirror μ) w p)
    (c : Branches ν w n) (e : Branches (mirror ν) w q) (hw : w ≠ 0)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) (a : ℂ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), b.part a t + d.part a t = c.part a t + e.part a t := by
  classical
  let S := zeros m ∪ zeros p ∪ zeros n ∪ zeros q
  let D : {κ : Measure ℝ} → [IsProbabilityMeasure κ] → {k : ℕ} → Branches κ w k → ℂ → ℂ → ℂ :=
    fun {_} _ {k} f a t => if a ∈ zeros k then f.coef a t else 0
  have hD {κ : Measure ℝ} [IsProbabilityMeasure κ] {k : ℕ} (f : Branches κ w k) (a : ℂ) :
      AnalyticAt ℂ (D f a) 0 := by
    by_cases h : a ∈ zeros k
    · simpa only [D, h, if_true] using f.coef_analytic h
    · simpa only [D, h, if_false] using analyticAt_const
  have hpart {κ : Measure ℝ} [IsProbabilityMeasure κ] {k : ℕ} (f : Branches κ w k) (a t : ℂ)
      (ht : t ≠ 0) : f.part a t =
        Complex.exp (-(w^2)/(2*t^2)) * (Complex.exp (-(w*a/t)) * D f a t) := by
    by_cases h : a ∈ zeros k
    · rw [f.part_of_mem h, f.term_eq h ht]
      simp only [D, h, if_true]
    · rw [f.part_of_notMem h]
      simp only [D, h, if_false, mul_zero]
  have hsum {κ : Measure ℝ} [IsProbabilityMeasure κ] {k : ℕ} (f : Branches κ w k) (t : ℂ)
      (hs : zeros k ⊆ S) : f.trace t = ∑ a ∈ S, f.part a t := by
    rw [Branches.trace, ← Finset.sum_subset hs fun a _ h => f.part_of_notMem h]
    exact Finset.sum_congr rfl fun a h => (f.part_of_mem h).symm
  have hs1 : zeros m ⊆ S := fun x hx => by simp [S, hx]
  have hs2 : zeros p ⊆ S := fun x hx => by simp [S, hx]
  have hs3 : zeros n ⊆ S := fun x hx => by simp [S, hx]
  have hs4 : zeros q ⊆ S := fun x hx => by simp [S, hx]
  have hreal : ∀ a ∈ S, a.im = 0 := by
    intro a h
    simp only [S, Finset.mem_union] at h
    rcases h with ((h | h) | h) | h <;> exact real h
  have hzero := separate (C := fun a t => D b a t + D d a t - (D c a t + D e a t)) hw S hreal
    (fun a _ => ((hD b a).add (hD d a)).sub ((hD c a).add (hD e a))) (by
      filter_upwards [paired_trace b d c e hl ha, self_mem_nhdsWithin] with t ht ht0
      have ht0' : t ≠ 0 := ht0
      rw [hsum b t hs1, hsum d t hs2, hsum c t hs3, hsum e t hs4, ← sub_eq_zero,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at ht
      have h1 : ∑ a ∈ S, (b.part a t + d.part a t - (c.part a t + e.part a t)) =
          Complex.exp (-(w^2)/(2*t^2)) * ∑ a ∈ S, Complex.exp (-(w*a/t)) *
            (D b a t + D d a t - (D c a t + D e a t)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hpart b a t ht0', hpart d a t ht0', hpart c a t ht0', hpart e a t ht0']
        ring
      rw [h1] at ht
      exact (mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _))
  by_cases haS : a ∈ S
  · filter_upwards [(hzero a haS).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    rw [hpart b a t ht0', hpart d a t ht0', hpart c a t ht0', hpart e a t ht0']
    linear_combination (Complex.exp (-(w^2)/(2*t^2)) * Complex.exp (-(w*a/t))) * ht
  · refine Eventually.of_forall fun t => ?_
    rw [b.part_of_notMem fun h => haS (hs1 h), d.part_of_notMem fun h => haS (hs2 h),
      c.part_of_notMem fun h => haS (hs3 h), e.part_of_notMem fun h => haS (hs4 h)]

end MMSE.Symm
