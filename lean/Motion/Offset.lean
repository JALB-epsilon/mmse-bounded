import Motion.Envelope

/-! Variation of the difference between a point and the running maximum. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a R D : ℝ} {x y : ℝ} {p q : ι → ℝ}

/-- Only the change of the relative positions appears in the estimate. -/
theorem offset (ha : 0 < a) (hr : 0 < R)
    (hd : ∀ i, |(x - p i) - (y - q i)| ≤ D) :
    x - y ≤ envelope a R p x - envelope a R q y +
      4 * Fintype.card ι * a * log (1 + D / a) := by
  obtain ⟨u, hu, hy⟩ := envelope_attained ha hr q y
  have hl := le_envelope ha hu p x
  have hk (i) : kernel a (x + u - p i) - kernel a (y + u - q i) ≤
      4 * a * log (1 + D / a) := by
    apply (le_abs_self _).trans
    apply (kernel_sub ha _ _).trans
    rw [show x + u - p i - (y + u - q i) = (x - p i) - (y - q i) by ring]
    have hD := hd i
    gcongr
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hk i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [hy]
  unfold potential at hl ⊢
  linarith

theorem small_left (ha : 0 < a)
    (hR : ∀ i, x - p i + 2 * a * Fintype.card ι ≤ R) : load a p (x + -R) < 1 := by
  let n := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh (i) : weight a (x + -R - p i) ≤ 2 * a / (a + 2 * a * n) := by
    have h : 2 * a * n ≤ |x + -R - p i| := by
      apply le_trans _ (neg_le_abs _)
      dsimp [n]
      linarith [hR i]
    unfold weight
    gcongr
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hh i).trans_lt
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change n * _ < 1
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

/-- A single truncation works for every time on a compact interval. -/
theorem far_left (ha : 0 < a) {t₀ t₁ : ℝ} {p : ℝ → ι → ℝ} {x : ℝ → ℝ}
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc t₀ t₁))
    (hx : ContinuousOn x (Icc t₀ t₁)) :
    ∃ R > 0, ∀ t ∈ Icc t₀ t₁, load a (p t) (x t + -R) < 1 := by
  have h (i) := isCompact_Icc.bddAbove_image (hx.sub (hp i))
  choose M hM using h
  refine ⟨1 + (∑ i, |M i|) + 2 * a * Fintype.card ι, by positivity, ?_⟩
  intro t ht
  apply small_left ha
  intro i
  have hi : x t - p t i ≤ M i := hM i (mem_image_of_mem _ ht)
  have hm := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ |M j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (M i)]

end MMSE.Motion
