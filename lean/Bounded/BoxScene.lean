import Bounded.QuietStep
import Bounded.Good
import Bounded.Terminal

/-! The estimate on an interval comparable to the scale: the displacement of the zero is at most
a multiple of the total growth of the two lags. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

theorem Slow.mono {x : ℝ → ℝ} {ν ν' : ℝ} (h : Slow x ν) (hν : ν ≤ ν') : Slow x ν' := by
  obtain ⟨hc, F, hF, hd⟩ := h
  exact ⟨hc, F, hF, fun t ht ↦ (hd t ht).imp fun w hw ↦ ⟨hw.1, hw.2.trans hν⟩⟩

theorem Slow.dist_le {x : ℝ → ℝ} {ν : ℝ} (h : Slow x ν) (s t : ℝ) : |x s - x t| ≤ ν * |s - t| := by
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h.lipschitz hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_comm]
    exact h.lipschitz hst

/-- An entire function that is not zero has no disc of zeros. -/
theorem exists_ne_in_ball {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∃ z, F z ≠ 0) (c : ℂ)
    {r : ℝ} (hr : 0 < r) : ∃ z ∈ ball c r, F z ≠ 0 := by
  by_contra! hcon
  obtain ⟨z, hz⟩ := h
  have h1 := (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℂ))) (z₀ := c)
    (Filter.eventually_of_mem (ball_mem_nhds c hr) hcon)
  exact hz (congrFun h1 z)

section Leaf

variable {N : ℕ} {k₀ k T R₁ B K J Φ α β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
  {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ : ℝ} {x : ℝ → ℝ} {Z : ℝ → ℂ}
  {A B₁ H η ε₀ D k₁ ℛ : ℝ}

/-- A final interval with few zeros. -/
theorem Scene.leaf_good (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁)
    (hA : 8 + α ≤ A) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 100) (hηk : 32 * η ≤ k₀) (hε₀ : 0 ≤ ε₀)
    (hε1 : ε₀ ≤ 1 / 2) (hεK : ε₀ * (12 * K) ≤ k₀) (hB : B ≤ k₀ / 8) {i : ℝ × ℝ}
    (hd1 : 1 ≤ i.2) (hd2 : i.2 < 2) (h0 : S₀ ≤ i.1 - i.2) (h1 : i.1 ≤ S₁)
    (hq : Quiet α A ε₀ k T y₁ y₂ Z i) (hh : Held Z η i) (hx : Slow x (2 * η))
    (hxi : x i.1 = (Z i.1).re) (hxX : ∀ t ∈ Icc (i.1 - i.2) i.1, x t + k * |t - T| ≤ X)
    (hZ : ContinuousOn Z (Icc (i.1 - i.2) i.1))
    (hZ0 : ∀ t ∈ Icc (i.1 - i.2) i.1, pair k g₁ g₂ t (Z t) = 0)
    (hZR : ∀ t ∈ Icc (i.1 - i.2) i.1, ‖Z t‖ + k * |t - T| ≤ R₁) :
    swing Z i ≤ (1 + (1 + 2 * K / α) / k₀) * (1 + 2 * K / (α * κ)) *
      (B * i.2 + (height α R y₁ y₂ k T x i.1 - height α R y₁ y₂ k T x (i.1 - i.2))) := by
  obtain ⟨τ, d⟩ := i
  dsimp only at *
  have hα := h.one_le_α
  have hα0 := h.α_pos
  have hK := h.K_pos
  have hsub : Icc (τ - d) τ ⊆ Icc (τ - 3 * d) τ := Icc_subset_Icc_left (by linarith)
  have hr : 8 * d ≤ A * d := by nlinarith
  have hηd : η * d ≤ 1 / 100 * d := mul_le_mul_of_nonneg_right hη1 (by linarith)
  have hηd0 : 0 ≤ η * d := by positivity
  have hαr : α ≤ A * d := by nlinarith
  refine swing_le (by dsimp only; linarith) (h.good (r := A * d) (s := ε₀ * d) (by linarith) h0 h1
    hαr ?_ ?_ ?_ (fun t ht ↦ (hq t (hsub ht)).1) (fun t ht ↦ (hq t (hsub ht)).2)
    (hx.mono (by linarith)) hxX (fun t ht ↦ ?_) hZ hZ0 (fun t ht ↦ ?_) hZR)
  · have h2 : 1 / 2 ≤ log (1 + A * d / α) := by
      have h3 : log 2 ≤ log (1 + A * d / α) := by
        refine log_le_log two_pos ?_
        have : 1 ≤ A * d / α := by rwa [one_le_div hα0]
        linarith
      linarith [log_two_gt_d9]
    nlinarith
  · nlinarith
  · have h2 : ε₀ * d / (A * d) = ε₀ / A := mul_div_mul_right _ _ (by linarith)
    rw [h2]
    have h3 : 12 * K / α * (ε₀ / A) ≤ k₀ / 8 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by norm_num)]
      have h4 : 8 ≤ α * A := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 h.k₀_pos.le]
    linarith
  · rw [← hxi]
    refine (hx.dist_le t τ).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    have : 2 * η * (τ - t) ≤ 2 * η * d :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by linarith)
    linarith
  · exact (hh.1 t (hsub ht)).trans (by dsimp only; linarith)

/-- A final interval with many zeros. -/
theorem Scene.leaf_bad (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁)
    (hA : 8 + α ≤ A) (hη : 0 ≤ η) (hηk : 32 * η ≤ k₀) (hε1 : ε₀ ≤ 1 / 2)
    (hB₁ : 1 ≤ B₁) (hB₁' : 16 * A ≤ k₀ * B₁) {i : ℝ × ℝ} (hd1 : 1 ≤ i.2)
    (h0 : S₀ ≤ i.1 - (B₁ + 3) * i.2) (h1 : i.1 + (B₁ + 3) * i.2 ≤ S₁)
    (hq : ¬Quiet α A ε₀ k T y₁ y₂ Z i) (hx : Slow x (2 * η))
    (hxi : x i.1 = (Z i.1).re)
    (hX : ∀ v ∈ Icc (i.1 - (B₁ + 3) * i.2) (i.1 + (B₁ + 3) * i.2),
      max (x v) ((Z i.1).re + k₀ / 2 * (B₁ * i.2)) + k * |v - T| ≤ X) :
    ε₀ * i.2 ≤ height α R y₁ y₂ k T x (i.1 + (B₁ + 3) * i.2) -
      height α R y₁ y₂ k T x (i.1 - (B₁ + 3) * i.2) := by
  obtain ⟨τ, d⟩ := i
  unfold Quiet at hq
  dsimp only at *
  push_neg at hq
  obtain ⟨t, ht, hq⟩ := hq
  have hα := h.one_le_α
  have hx' := hx.mono (show 2 * η ≤ k₀ / 2 by linarith)
  have hBd : 0 ≤ B₁ * d := by positivity
  have hle : ∀ v ∈ Icc (τ - (B₁ + 3) * d) (τ + (B₁ + 3) * d), x v + k * |v - T| ≤ X :=
    fun v hv ↦ (add_le_add (le_max_left _ _) le_rfl).trans (hX v hv)
  have hnear {v : ℝ} (hv : |v - τ| ≤ (B₁ + 3) * d) :
      |x v - (Z τ).re| + 4 * (A * d) ≤ k₀ / 2 * (B₁ * d) := by
    rw [← hxi]
    have h2 : 2 * η * |v - τ| ≤ 2 * η * ((B₁ + 3) * d) :=
      mul_le_mul_of_nonneg_left hv (by linarith)
    have h3 : 2 * η * ((B₁ + 3) * d) ≤ k₀ / 4 * (B₁ * d) := by
      have h4 : 2 * η * (B₁ + 3) ≤ k₀ / 4 * B₁ := by nlinarith [h.k₀_pos]
      calc _ = 2 * η * (B₁ + 3) * d := by ring
        _ ≤ k₀ / 4 * B₁ * d := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = _ := by ring
    have h4 : 4 * (A * d) ≤ k₀ / 4 * (B₁ * d) := by
      calc _ = 16 * A * d / 4 := by ring
        _ ≤ k₀ * B₁ * d / 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB₁' (by linarith)) (by norm_num)
        _ = _ := by ring
    linarith [hx.dist_le v τ]
  have hsub1 : τ - (B₁ + 3) * d ≤ t - B₁ * d := by linarith [ht.1]
  have hsub2 : t + B₁ * d ≤ τ + (B₁ + 3) * d := by linarith [ht.2]
  have key := h.jump (t := t) (τ := B₁ * d) (r := A * d) (u := (Z τ).re) (s := ε₀ * d) (x := x)
    (by nlinarith) (by nlinarith) (h0.trans hsub1) (hsub2.trans h1) hx'
    (hnear (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]))
    (hnear (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]))
    (fun v hv ↦ hX v ⟨hsub1.trans hv.1, hv.2.trans hsub2⟩) (by nlinarith) (by
      by_cases h2 : ∑ j, push α (A * d) ((Z τ).re + k * (t - T)) (y₁ t j) ≤ ε₀ * d
      · exact Or.inr (hq h2).le
      · exact Or.inl (not_le.mp h2).le)
  have e1 := h.height_mono hsub1 h0 (by linarith) hx' fun v hv ↦
    hle v ⟨hv.1, by linarith [hv.2]⟩
  have e2 := h.height_mono hsub2 (by linarith) h1 hx' fun v hv ↦
    hle v ⟨by linarith [hv.1], hv.2⟩
  linarith

end Leaf

end MMSE.Bounded
