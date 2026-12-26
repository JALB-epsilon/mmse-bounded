import Bounded.BoxScene

/-! Adding the final intervals. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

/-- The bound for the size of a lag. -/
def lagSize (N : ℕ) (α X R Φ : ℝ) : ℝ := N * (4 * α * log (1 + (X + R + Φ) / α))

variable {N : ℕ} {k₀ k T R₁ B K J Φ α β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
  {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ : ℝ}

/-- The size of the two lags. -/
theorem Scene.abs_height_le (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁)
    {x : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc S₀ S₁) (hx : |x t| + k * |t - T| ≤ X) :
    |height α R y₁ y₂ k T x t| ≤ 2 * lagSize N α X R Φ := by
  have h1 {σ : ℝ} (hσ : |σ| = k) {y : ℝ → Fin N → ℝ} (hy : ∀ i, |y t i| ≤ Φ) :
      |seen α R y σ T t (x t)| ≤ lagSize N α X R Φ := by
    refine abs_lag_le h.α_pos h.R_pos (y t) hy ((abs_add_le _ _).trans ?_)
    rwa [abs_mul, hσ]
  have h2 := h1 (abs_of_pos h.k_pos) (h.swarm₁.bound t ht)
  have h3 := h1 (by rw [abs_neg, abs_of_pos h.k_pos]) (h.swarm₂.bound t ht)
  unfold height
  exact (abs_sub _ _).trans (by linarith)

/-- The growth of the two lags as one monotone function on the line. -/
theorem Scene.exists_growth (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁)
    {x : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q) (h0 : S₀ ≤ T - q) (h1 : T + q ≤ S₁) (hx : Slow x (k₀ / 2))
    (hX : ∀ t, |t - T| ≤ q → |x t| + k * |t - T| ≤ X) :
    ∃ W : ℝ → ℝ, Monotone W ∧ (∀ u, |W u| ≤ 2 * lagSize N α X R Φ) ∧
      ∀ t, |t - T| ≤ q → W (t - T) = height α R y₁ y₂ k T x t := by
  let cl : ℝ → ℝ := fun u ↦ max (T - q) (min (T + q) (T + u))
  have hcl (u : ℝ) : cl u ∈ Icc (T - q) (T + q) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have habs {v : ℝ} (hv : v ∈ Icc (T - q) (T + q)) : |v - T| ≤ q := by
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  refine ⟨fun u ↦ height α R y₁ y₂ k T x (cl u), fun u v huv ↦ ?_, fun u ↦ ?_, fun t ht ↦ ?_⟩
  · have hcm : cl u ≤ cl v := max_le_max le_rfl (min_le_min le_rfl (by linarith))
    refine h.height_mono hcm (h0.trans (hcl u).1) ((hcl v).2.trans h1) hx fun t ht ↦ ?_
    have := hX t (habs ⟨(hcl u).1.trans ht.1, ht.2.trans (hcl v).2⟩)
    linarith [le_abs_self (x t)]
  · exact h.abs_height_le ⟨h0.trans (hcl u).1, (hcl u).2.trans h1⟩ (hX _ (habs (hcl u)))
  · have h2 := abs_le.mp ht
    have h3 : cl (t - T) = t := by
      simp only [cl]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    dsimp only
    rw [h3]

/-- Sum over the final intervals. -/
theorem Scene.sum_leaves (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁)
    {A B₁ ε₀ η D : ℝ} {Z : ℝ → ℂ} {S : Finset (ℝ × ℝ)} {x : ℝ → ℝ}
    (hA : 8 + α ≤ A) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 100) (hηk : 32 * η ≤ k₀) (hε₀ : 0 < ε₀)
    (hε1 : ε₀ ≤ 1 / 2) (hεK : ε₀ * (12 * K) ≤ k₀) (hB : B ≤ k₀ / 8) (hB₁ : 1 ≤ B₁)
    (hB₁' : 16 * A ≤ k₀ * B₁) (hD : 1 ≤ D)
    (hS : Leaves Z η (Quiet α A ε₀ k T y₁ y₂ Z) T D S x)
    (h0 : S₀ ≤ T - (B₁ + 4) * D) (h1 : T + (B₁ + 4) * D ≤ S₁)
    (hX : ∀ t, |t - T| ≤ (B₁ + 4) * D → |x t| + k * |t - T| ≤ X)
    (hX' : ∀ t, |t - T| ≤ (B₁ + 4) * D → ∀ i ∈ S,
      (Z i.1).re + k₀ / 2 * (B₁ * i.2) + k * |t - T| ≤ X)
    (hZ : ContinuousOn Z (Icc (T - 3 * D) T))
    (hZ0 : ∀ t ∈ Icc (T - 3 * D) T, pair k g₁ g₂ t (Z t) = 0)
    (hZR : ∀ t ∈ Icc (T - 3 * D) T, ‖Z t‖ + k * |t - T| ≤ R₁) :
    ∑ i ∈ S, swing Z i ≤ (1 + (1 + 2 * K / α) / k₀) * (1 + 2 * K / (α * κ)) *
      (B * D + 4 * lagSize N α X R Φ) + 10 * (B₁ + 3) / ε₀ * (4 * lagSize N α X R Φ) := by
  classical
  have hk0 := h.k₀_pos
  have hκ := h.κ_pos
  have hα := h.α_pos
  have hK := h.K_pos
  have hx := hS.slow
  have hx' := hx.mono (show 2 * η ≤ k₀ / 2 by linarith)
  have hB₁0 : 0 < B₁ := by linarith
  obtain ⟨W, hWm, hWb, hWe⟩ := h.exists_growth (q := (B₁ + 4) * D) (by positivity) h0 h1 hx' hX
  have hpos {i : ℝ × ℝ} (hi : i ∈ S) {v : ℝ} (hv : |v - i.1| ≤ (B₁ + 3) * i.2) :
      |v - T| ≤ (B₁ + 4) * D := by
    obtain ⟨a1, a2, a3, a4⟩ := hS.size i hi
    have a5 : (B₁ + 3) * i.2 ≤ (B₁ + 3) * D := mul_le_mul_of_nonneg_left a2 (by positivity)
    have a6 := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith
  have hC : 0 ≤ (1 + (1 + 2 * K / α) / k₀) * (1 + 2 * K / (α * κ)) := by positivity
  have hgood : ∀ i ∈ S.filter (Quiet α A ε₀ k T y₁ y₂ Z), swing Z i ≤
      (1 + (1 + 2 * K / α) / k₀) * (1 + 2 * K / (α * κ)) *
        (B * i.2 + (W (i.1 - T) - W (i.1 - T - i.2))) := fun i hi ↦ by
    obtain ⟨hi, hq⟩ := Finset.mem_filter.mp hi
    obtain ⟨a1, a2, a3, a4⟩ := hS.size i hi
    have hsub : Icc (i.1 - i.2) i.1 ⊆ Icc (T - 3 * D) T := Icc_subset_Icc (by linarith) a4
    have b0 : ∀ t ∈ Icc (i.1 - i.2) i.1, |t - T| ≤ (B₁ + 4) * D := fun t ht ↦ hpos hi (by
      have : i.2 ≤ (B₁ + 3) * i.2 := le_mul_of_one_le_left (by linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    have b1 := b0 i.1 ⟨by linarith, le_rfl⟩
    have b2 := b0 (i.1 - i.2) ⟨le_rfl, by linarith⟩
    have c1 := abs_le.mp b1
    have c2 := abs_le.mp b2
    rw [hWe _ b1, show i.1 - T - i.2 = i.1 - i.2 - T by ring, hWe _ b2]
    exact h.leaf_good hA hη hη1 hηk hε₀.le hε1 hεK hB a1 (hS.kind i hi hq)
      (by linarith) (by linarith) hq (hS.held i hi) hx (hS.ends i hi)
      (fun t ht ↦ by linarith [hX t (b0 t ht), le_abs_self (x t)]) (hZ.mono hsub)
      (fun t ht ↦ hZ0 t (hsub ht)) fun t ht ↦ hZR t (hsub ht)
  have hbad : ∀ i ∈ S.filter fun i ↦ ¬Quiet α A ε₀ k T y₁ y₂ Z i, swing Z i ≤ 1 * i.2 :=
    fun i hi ↦ by
    obtain ⟨hi, -⟩ := Finset.mem_filter.mp hi
    obtain ⟨a1, a2, a3, a4⟩ := hS.size i hi
    have hh := hS.held i hi
    refine swing_le (by linarith) fun t ht ↦ ?_
    have ht' : t ∈ Icc (i.1 - 3 * i.2) i.1 := ⟨by linarith [ht.1], ht.2⟩
    have b1 := Complex.norm_le_abs_re_add_abs_im (Z t - Z i.1)
    rw [Complex.sub_re, Complex.sub_im] at b1
    have b2 : η * i.2 ≤ 1 / 100 * i.2 := mul_le_mul_of_nonneg_right hη1 (by linarith)
    linarith [hh.1 t ht', hh.2 t ht']
  have hinc : ∀ i ∈ S.filter fun i ↦ ¬Quiet α A ε₀ k T y₁ y₂ Z i,
      ε₀ * i.2 ≤ W (i.1 - T + (B₁ + 3) * i.2) - W (i.1 - T - (B₁ + 3) * i.2) := fun i hi ↦ by
    obtain ⟨hi, hq⟩ := Finset.mem_filter.mp hi
    obtain ⟨a1, a2, a3, a4⟩ := hS.size i hi
    have hnn : 0 ≤ (B₁ + 3) * i.2 := by positivity
    have b1 := hpos hi (v := i.1 + (B₁ + 3) * i.2) (by
      rw [add_sub_cancel_left, abs_of_nonneg hnn])
    have b2 := hpos hi (v := i.1 - (B₁ + 3) * i.2) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hnn])
    have c1 := abs_le.mp b1
    have c2 := abs_le.mp b2
    rw [show i.1 - T + (B₁ + 3) * i.2 = i.1 + (B₁ + 3) * i.2 - T by ring, hWe _ b1,
      show i.1 - T - (B₁ + 3) * i.2 = i.1 - (B₁ + 3) * i.2 - T by ring, hWe _ b2]
    refine h.leaf_bad hA hη hηk hε1 hB₁ hB₁' a1 (by linarith) (by linarith) hq hx
      (hS.ends i hi) fun v hv ↦ ?_
    have b3 : |v - T| ≤ (B₁ + 4) * D := hpos hi (by
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2])
    rw [max_add]
    exact max_le (by linarith [hX v b3, le_abs_self (x v)]) (hX' v b3 i hi)
  have key := terminal_sum (S.filter (Quiet α A ε₀ k T y₁ y₂ Z))
    (S.filter fun i ↦ ¬Quiet α A ε₀ k T y₁ y₂ Z i) (t := fun i ↦ i.1 - T) (d := fun i ↦ i.2)
    (δ := swing Z) (D := D) (m := -(2 * lagSize N α X R Φ)) (M := 2 * lagSize N α X R Φ)
    (by linarith) (by positivity) hε₀ hC zero_le_one h.B_nonneg (fun i hi ↦ by
      rw [Finset.filter_union_filter_not_eq] at hi
      linarith [(hS.size i hi).1]) (by
      rw [Finset.filter_union_filter_not_eq]
      intro i hi j hj hij
      have h1 := hS.disj hi hj hij
      refine Set.disjoint_left.mpr fun u hu hu' ↦ ?_
      have e1 : u + T ∈ Ioo (i.1 - i.2) i.1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have e2 : u + T ∈ Ioo (j.1 - j.2) j.1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      exact Set.disjoint_left.mp h1 e1 e2) (fun i hi ↦ by
      rw [Finset.filter_union_filter_not_eq] at hi
      obtain ⟨a1, a2, a3, a4⟩ := hS.size i hi
      constructor <;> linarith) hWm (fun u ↦ (abs_le.mp (hWb u)).1)
    (fun u ↦ (abs_le.mp (hWb u)).2) hgood hbad hinc (by linarith)
  rw [Finset.sum_filter_add_sum_filter_not] at key
  refine key.trans (le_of_eq ?_)
  ring

end MMSE.Bounded
