import Motion.Pair
import Motion.Comparison

/-! Contact conditions and continuity of a running maximum. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a R : ℝ}

/-- The function whose running maximum we use. -/
def potential (a : ℝ) (p : ι → ℝ) (s : ℝ) : ℝ := s - ∑ i, kernel a (s - p i)

/-- The largest potential to the left within distance `R`. -/
def envelope (a R : ℝ) (p : ι → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun u ↦ potential a p (x + u)) '' Icc (-R) 0)

theorem potential_deriv (ha : 0 < a) (p : ι → ℝ) (s : ℝ) :
    HasDerivAt (potential a p) (1 - load a p s) s := by
  refine (hasDerivAt_id' s).fun_sub (HasDerivAt.fun_sum
    (A := fun i s ↦ kernel a (s - p i)) ?_)
  intro i _
  simpa only [Function.comp_def, mul_one] using
    (kernel_deriv ha (s - p i)).comp s ((hasDerivAt_id' s).sub_const (p i))

theorem potential_time (ha : 0 < a) {p : ℝ → ι → ℝ} {t : ℝ} {v : ι → ℝ}
    (hp : ∀ i, HasDerivAt (fun y ↦ p y i) (v i) t)
    {s : ℝ → ℝ} {w : ℝ} (hs : HasDerivAt s w t) :
    HasDerivAt (fun y ↦ potential a (p y) (s y))
      ((1 - load a (p t) (s t)) * w + ∑ i, weight a (s t - p t i) * v i) t := by
  have h₁ : HasDerivAt (fun y ↦ ∑ i, kernel a (s y - p y i))
      (∑ i, weight a (s t - p t i) * (w - v i)) t := by
    refine HasDerivAt.fun_sum (A := fun i y ↦ kernel a (s y - p y i)) ?_
    intro i _
    exact (kernel_deriv ha (s t - p t i)).comp t (hs.fun_sub (hp i))
  rw [show (1 - load a (p t) (s t)) * w + ∑ i, weight a (s t - p t i) * v i =
        w - ∑ i, weight a (s t - p t i) * (w - v i) by
    simp only [load, sub_mul, one_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    ring]
  exact hs.fun_sub h₁

theorem cont_potential (ha : 0 < a) (p : ι → ℝ) (x : ℝ) :
    Continuous fun u ↦ potential a p (x + u) := by
  have hh : Continuous (potential a p) :=
    continuous_iff_continuousAt.mpr fun s ↦ (potential_deriv ha p s).continuousAt
  exact hh.comp (continuous_const.add continuous_id)

theorem le_envelope (ha : 0 < a) {u : ℝ} (hu : u ∈ Icc (-R) 0)
    (p : ι → ℝ) (x : ℝ) : potential a p (x + u) ≤ envelope a R p x :=
  ContinuousOn.le_sSup_image_Icc (cont_potential ha p x).continuousOn hu

theorem envelope_attained (ha : 0 < a) (hr : 0 < R) (p : ι → ℝ) (x : ℝ) :
    ∃ u ∈ Icc (-R) 0, envelope a R p x = potential a p (x + u) :=
  isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr (neg_nonpos.mpr hr.le))
    (cont_potential ha p x).continuousOn

theorem cont_envelope (ha : 0 < a) (R : ℝ) {p : ℝ → ι → ℝ} {x : ℝ → ℝ}
    {I : Set ℝ} (hp : ∀ i, ContinuousOn (fun t ↦ p t i) I) (hx : ContinuousOn x I) :
    ContinuousOn (fun t ↦ envelope a R (p t) (x t)) I := by
  rw [continuousOn_iff_continuous_restrict]
  let g := fun (t : I) (u : ℝ) ↦ potential a (p t) (x t + u)
  apply isCompact_Icc.continuous_sSup (f := g)
  have h₁ : Continuous (fun y : I × ℝ ↦ x y.1 + y.2) :=
    (hx.restrict.comp continuous_fst).add continuous_snd
  refine h₁.sub (continuous_finset_sum _ fun i _ ↦ ?_)
  exact (continuous_kernel ha).comp (h₁.sub ((hp i).restrict.comp continuous_fst))

theorem contact (ha : 0 < a) (hr : 0 < R) (p : ι → ℝ) (x : ℝ)
    (hleft : load a p (x + -R) < 1) :
    ∃ u ∈ Ioc (-R) 0, envelope a R p x = potential a p (x + u) ∧
      load a p (x + u) ≤ 1 ∧ (u < 0 → load a p (x + u) = 1) := by
  obtain ⟨u, hu, he⟩ := envelope_attained ha hr p x
  have hder : HasDerivAt (fun v ↦ potential a p (x + v)) (1 - load a p (x + u)) u := by
    simpa only [mul_one, Function.comp_def] using
      (potential_deriv ha p (x + u)).comp u ((hasDerivAt_id' u).const_add x)
  have hm (v : ℝ) (hv : v ∈ Icc (-R) 0) : potential a p (x + v) ≤ potential a p (x + u) :=
    (le_envelope ha hv p x).trans he.le
  have hneg (h : u < 0) : 1 - load a p (x + u) ≤ 0 := deriv_right_nonpos hder (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with v (huv : u < v) (hv : v < 0) using hm v ⟨hu.1.trans huv.le, hv.le⟩)
  have hl : -R < u := lt_of_le_of_ne hu.1 (by
    rintro rfl
    exact (sub_pos.mpr hleft).not_ge (hneg (neg_neg_of_pos hr)))
  have hpos : 0 ≤ 1 - load a p (x + u) := deriv_left_nonneg hder (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)]
      with v (huv : v < u) (hv : -R < v) using hm v ⟨hv.le, huv.le.trans hu.2⟩)
  exact ⟨u, ⟨hl, hu.2⟩, he, sub_nonneg.mp hpos, fun h ↦ (sub_eq_zero.mp (le_antisymm
    (hneg h) hpos)).symm⟩

end MMSE.Motion
