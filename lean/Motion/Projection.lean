import Motion.Offset

/-! Displacement of a continuous path through the weighted configuration. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a R C D A B t t₀ t₁ : ℝ}
  {p : ℝ → ι → ℝ} {v : ι → ℝ} {x : ℝ → ℝ}

/-- A path can move fast only in regions of large total weight. -/
def SparseSpeed (a C : ℝ) (p : ℝ → ι → ℝ) (x : ℝ → ℝ) (t : ℝ) : Prop :=
  load a (p t) (x t) ≤ 1 → ∃ d, HasDerivAt x d t ∧ -C ≤ d

theorem touch_projection (ha : 0 < a) (hr : 0 < R)
    (hleft : load a (p t) (x t + -R) < 1)
    (hv : ∀ i, HasDerivAt (fun y ↦ p y i) (v i) t)
    (hx : ContinuousAt x t) (hxv : SparseSpeed a C p x t)
    (hforce : ∀ s, load a (p t) s ≤ 1 →
      -(C * load a (p t) s) ≤ ∑ i, weight a (s - p t i) * v i) :
    Touch (fun y ↦ envelope a R (p y) (x y)) t C := by
  obtain ⟨u, hu, he, hl, hm⟩ := contact ha hr (p t) (x t) hleft
  rcases hu.2.eq_or_lt with h | h
  · subst u
    rw [add_zero] at hl he
    obtain ⟨d, hd, hd'⟩ := hxv hl
    refine ⟨_, _, potential_time ha hv hd, ?_, he, ?_⟩
    · linarith [hforce _ hl, mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hl)]
    · exact Eventually.of_forall fun y ↦ by
        simpa only [add_zero] using le_envelope ha (Ioc_subset_Icc_self hu) (p y) (x y)
  · let s := x t + u
    have hle : load a (p t) s = 1 := hm h
    refine ⟨_, _, potential_time ha hv (hasDerivAt_const t s), ?_, he, ?_⟩
    · have hbound := hforce s hle.le
      simpa only [hle, mul_one, mul_zero, zero_add] using hbound
    · have hup : s - x t ∈ Ioo (-R) 0 := by
        simpa only [s, add_sub_cancel_left] using (show u ∈ Ioo (-R) 0 from ⟨hu.1, h⟩)
      have hnear : ∀ᶠ y in 𝓝 t, s - x y ∈ Ioo (-R) 0 :=
        (continuousAt_const.sub hx) (isOpen_Ioo.mem_nhds hup)
      filter_upwards [hnear] with y hy
      have hh := le_envelope ha (Ioo_subset_Icc_self hy) (p y) (x y)
      simpa only [add_sub_cancel] using hh

theorem projection (ha : 0 < a) (hab : t₀ ≤ t₁) {E : Set ℝ} (he : E.Finite)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (hx : ContinuousOn x (Icc t₀ t₁))
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → SparseSpeed a C p x t ∧
      ∃ v : ι → ℝ, (∀ i, HasDerivAt (fun y ↦ p y i) (v i) t) ∧
        ∀ s, load a (p t) s ≤ 1 →
          -(C * load a (p t) s) ≤ ∑ i, weight a (s - p t i) * v i)
    (hd : ∀ i, |(x t₀ - p t₀ i) - (x t₁ - p t₁ i)| ≤ D) :
    x t₀ - x t₁ ≤ C * (t₁ - t₀) + 4 * Fintype.card ι * a * log (1 + D / a) := by
  obtain ⟨R, hr, hleft⟩ := far_left ha hp hx
  have htest : ∀ t ∈ Ioo t₀ t₁, t ∉ E →
      Touch (fun y ↦ envelope a R (p y) (x y)) t C := by
    intro t ht hn
    obtain ⟨hxv, v, hv, hforce⟩ := h t ht hn
    exact touch_projection (p := p) (x := x) (v := v) ha hr
      (hleft t (Ioo_subset_Icc_self ht)) hv
      (hx.continuousAt (Icc_mem_nhds ht.1 ht.2)) hxv hforce
  have heq := compare_finite he hab (cont_envelope ha R hp hx) htest
  exact (offset (p := p t₀) (q := p t₁) (x := x t₀) (y := x t₁) ha hr hd).trans
    (add_le_add_left heq _)

theorem Forces.control {p v : ι → ℝ} (h : Forces A B p v)
    (ha : 0 < a) (hA : 0 ≤ A) (s : ℝ) (hl : load a p s ≤ 1) :
    -((A / (4 * a) + B) * load a p s) ≤ ∑ i, weight a (s - p i) * v i := by
  apply le_trans _ (abs_le.mp (h.cancel ha s)).1
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_of_le_one_right (by positivity) hl) B) (load_nonneg ha p s))

theorem listed_speed (ha : 0 < a) (hx : ∃ i, x t = p t i) : SparseSpeed a C p x t := by
  intro hl
  obtain ⟨i, hi⟩ := hx
  rw [hi] at hl
  linarith [load_at_point ha (p t) i]

end MMSE.Motion
