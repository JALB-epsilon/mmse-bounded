import Contour.Selection

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

/-! # The family of zeros near a fixed zero of the transform -/

structure Branches (μ : Measure ℝ) (w : ℂ) (m : ℕ) where
  ord : Order μ w m
  x : ℂ → ℂ → ℂ
  limit : ∀ a ∈ zeros m, Tendsto (x a) (𝓝 0) (𝓝 a)
  root : ∀ a ∈ zeros m, ∀ᶠ t in 𝓝 0, moment μ 0 (t^2) (w+t*x a t) = 0

theorem Order.branches (h : Order μ w m) : Nonempty (Branches μ w m) := by
  choose! x hx he using fun a ha => h.select (a:=a) ha
  exact ⟨h,x,hx,he⟩

namespace Branches

variable (b : Branches μ w m)

def point (t a : ℂ) := w + t * b.x a t
def divisor (t z : ℂ) := ∏ a ∈ zeros m, (z - b.point t a)

section
omit [IsProbabilityMeasure μ]

lemma point_limit (ha : a ∈ zeros m) :
    Tendsto (fun t => b.point t a) (𝓝 0) (𝓝 w) := by
  simpa only [point, id_eq, zero_mul, add_zero] using
    (tendsto_const_nhds (x:=w)).add (tendsto_id.mul (b.limit a ha))

lemma div_limit (z : ℂ) :
    Tendsto (fun q : ℂ × ℂ => b.divisor q.1 q.2) (𝓝 (0,z)) (𝓝 ((z-w)^m)) := by
  have he : (∏ _a ∈ zeros m, (z-w)) = (z-w)^m := by rw [Finset.prod_const, zeros_card]
  rw [← he]
  refine tendsto_finset_prod _ fun a ha => ?_
  rw [nhds_prod_eq]
  exact tendsto_snd.sub ((b.point_limit ha).comp tendsto_fst)

lemma inside {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝 0, ∀ a ∈ zeros m, b.point t a ∈ ball w r :=
  (zeros m).eventually_all.mpr fun _ ha => (b.point_limit ha).eventually (ball_mem_nhds w hr)

lemma inj : ∀ᶠ t in 𝓝[≠] 0, Set.InjOn (b.point t) ↑(zeros m) := by
  have h : ∀ᶠ t in 𝓝 0, ∀ a ∈ zeros m, ∀ c ∈ zeros m, a ≠ c → b.x a t ≠ b.x c t := by
    refine (zeros m).eventually_all.mpr fun a ha =>
      (zeros m).eventually_all.mpr fun c hc => ?_
    by_cases h : a = c
    · exact Eventually.of_forall fun _ he => False.elim (he h)
    filter_upwards [((b.limit a ha).sub (b.limit c hc)).eventually_ne (sub_ne_zero.mpr h)]
      with t ht
    exact fun _ => sub_ne_zero.mp ht
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  intro a ha c hc he
  by_contra hne
  exact ht a ha c hc hne (mul_left_cancel₀ (show t ≠ 0 from ht') (add_left_cancel he))

end

lemma slope_limit (ha : a ∈ zeros m) :
    Tendsto (fun t => profile μ w 1 (m-1) t (b.x a t)) (𝓝 0)
      (𝓝 (profile μ w 1 (m-1) 0 a)) := by
  have ht : Tendsto (fun t => (t, b.x a t)) (𝓝 (0:ℂ)) (𝓝 (0,a)) :=
    tendsto_id.prodMk_nhds (b.limit a ha)
  have hh := ((profile_cont b.ord.compact w 1 (m-1)).tendsto (0,a)).comp ht
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hh

include b in
lemma slope_ne (ha : a ∈ zeros m) : profile μ w 1 (m-1) 0 a ≠ 0 := by
  cases m with
  | zero => simp [mem_zeros] at ha
  | succ m => exact b.ord.slope_nonzero ha

lemma slope_eq (ha : a ∈ zeros m) (t : ℂ) :
    moment μ 1 (t^2) (b.point t a) = t^(m-1) * profile μ w 1 (m-1) t (b.x a t) := by
  cases m with
  | zero => simp [mem_zeros] at ha
  | succ m => exact b.ord.expand1 _ _

lemma slope : ∀ᶠ t in 𝓝[≠] 0, ∀ a ∈ zeros m, moment μ 1 (t^2) (b.point t a) ≠ 0 := by
  refine (zeros m).eventually_all.mpr fun a ha => ?_
  filter_upwards [((b.slope_limit ha).eventually_ne (b.slope_ne ha)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2
  rw [b.slope_eq ha]
  exact mul_ne_zero (pow_ne_zero _ (show t ≠ 0 from h2)) h1

end Branches

/-- Divide a holomorphic function by a finite product of distinct linear factors. -/
theorem divide_out {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) (p : ℂ → ℂ) (hi : Set.InjOn p ↑S) (hz : ∀ a ∈ S, f (p a) = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (∏ a ∈ S, (z - p a)) * g z := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f,hf,by simp⟩
  | @insert a S ha ih =>
    have he : ∀ z, (z - p a) * dslope f (p a) z = f z := by
      intro z
      simpa only [smul_eq_mul, hz _ (Finset.mem_insert_self _ _), sub_zero] using
        sub_smul_dslope f (p a) z
    have hd : Differentiable ℂ (dslope f (p a)) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
    have hs : (↑S : Set ℂ) ⊆ ↑(insert a S : Finset ℂ) :=
      fun _ h => Finset.mem_insert_of_mem h
    have hD : ∀ c ∈ S, dslope f (p a) (p c) = 0 := by
      intro c hc
      have hn : p c ≠ p a := fun h => ha
        (hi (hs hc) (Finset.mem_insert_self _ _) h ▸ hc)
      exact (mul_eq_zero.mp ((he _).trans (hz c (hs hc)))).resolve_left (sub_ne_zero.mpr hn)
    obtain ⟨g,hg,hg'⟩ := ih hd (hi.mono hs) hD
    refine ⟨g,hg,fun z => ?_⟩
    rw [← he, Finset.prod_insert ha, hg', mul_assoc]

end MMSE.Symm
