import Bounded.Confine

/-! Following a zero backwards in time in coordinates that move with the drift. -/

noncomputable section
open Set Metric Real

namespace MMSE.Bounded

variable {G : ℂ → ℂ} {c s : ℂ} {ρ b : ℝ} {N : ℕ}

/-- Translation of the disc. -/
theorem Represented.recentre (h : Represented G (c - s) ρ N b) :
    Represented (fun z ↦ G (z - s)) c ρ N b := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  have hm {z : ℂ} (hz : z ∈ ball c ρ) : z - s ∈ ball (c - s) ρ := by
    rw [mem_ball_iff_norm] at hz ⊢
    rwa [sub_sub_sub_cancel_right]
  refine ⟨n, fun i ↦ p i + s, fun z ↦ k (z - s), hn,
    hd.comp (by fun_prop) fun z hz ↦ hm hz, fun z hz ↦ ?_, fun z hz ↦ h0 _ (hm hz),
    fun z hz ↦ ?_⟩
  · dsimp only
    rw [heq _ (hm hz)]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  · have h1 : logDeriv (fun z ↦ k (z - s)) z = logDeriv k (z - s) := by
      rw [logDeriv_apply, logDeriv_apply]
      congr 1
      exact deriv_comp_sub_const _ _ _
    rw [h1]
    exact hk _ (hm hz)

theorem Heat.shift_univ {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} (hg : Heat g a a₀ univ univ) (s : ℂ) :
    Heat (MMSE.Bounded.shift g a s) 0 a₀ univ univ :=
  hg.shift isOpen_univ isOpen_univ fun _ _ _ _ ↦ trivial

/-- A path that cannot reach the boundary of a disc stays in it, backwards in time. -/
theorem confined_back {Z : ℝ → ℂ} {c : ℂ} {a b ρ : ℝ} (hZ : ContinuousOn Z (Icc a b))
    (h0 : ‖Z b - c‖ ≤ ρ)
    (h : ∀ t ∈ Icc a b, (∀ s ∈ Icc t b, Z s ∈ closedBall c ρ) → ‖Z t - c‖ ≠ ρ) :
    ∀ t ∈ Icc a b, Z t ∈ closedBall c ρ := by
  have hn : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := confined (Z := fun t ↦ Z (-t)) (c := c) (ρ := ρ) (a := -b) (b := -a)
    (hZ.comp continuousOn_neg hn) (by simpa using h0) fun t ht hin ↦
      h (-t) (hn t ht) fun s hs ↦ by
        have := hin (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa only [neg_neg] using this
  intro t ht
  have := h1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using this

/-- With few zeros near the moving disc, a zero follows the drift. -/
theorem exists_follow {L : ℝ} (hL : 0 < L) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (F : ℂ → ℂ → ℂ) (k r t₀ τ b : ℝ) (n : ℕ) (Z : ℝ → ℂ), 1 ≤ r → 1 ≤ n → 0 ≤ τ →
      τ ≤ L * r → n * log (2 + r) ≤ ε * r → 0 ≤ b → b ≤ ε → Heat F k 0 univ univ →
      (∀ t ∈ Icc (t₀ - τ) t₀,
        Represented (F t) (Z t₀ - k * (t - t₀)) (6 * r) (80 * n) (192 * n / r + b)) →
      ContinuousOn Z (Icc (t₀ - τ) t₀) → (∀ t ∈ Icc (t₀ - τ) t₀, F t (Z t) = 0) →
      ‖Z (t₀ - τ) - k * τ - Z t₀‖ ≤ 2 * r := by
  obtain ⟨A, hA, hdisp⟩ := exists_displacement
  obtain ⟨C, hC, hnum⟩ := small_numeric (K := 384) (A := A) (η := min (1 / 2) (1 / (4 * A * L)))
    (by norm_num) hA (by positivity)
  set η := min (1 / 2) (1 / (4 * A * L)) with hη
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : A * η * L ≤ 1 / 4 := by
    have h1 : η ≤ 1 / (4 * A * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨min (1 / C) (1 / (4 * A * L)), by positivity,
    fun F k r t₀ τ b n Z hr hn hτ hτL hs hb hbε hF hrep hZ hZ0 ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb2 : A * b * L ≤ 1 / 4 := by
    have h1 : b ≤ 1 / (4 * A * L) := hbε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsC : C * (n * log (2 + 2 * r)) ≤ 2 * r := by
    have h1 : log (2 + 2 * r) ≤ 2 * log (2 + r) := by
      have h2 : log ((2 + r) ^ 2) = 2 * log (2 + r) := by rw [log_pow]; norm_num
      rw [← h2]
      exact log_le_log (by positivity) (by nlinarith)
    have h2 : n * log (2 + r) ≤ 1 / C * r :=
      hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hC] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * n by positivity)]
  obtain ⟨α, hα, hα1, hα2⟩ := hnum (2 * r) n (192 * n / r) (80 * n) (by linarith) hn1 hsC
    (by push_cast; linarith) (by positivity) (le_of_eq (by field_simp; norm_num))
  let W : ℝ → ℂ := fun t ↦ Z t + k * (t - t₀)
  have hWc : ContinuousOn W (Icc (t₀ - τ) t₀) := hZ.add (by fun_prop)
  have hW0 : W t₀ = Z t₀ := by simp [W]
  have hstep (t : ℝ) (ht : t ∈ Icc (t₀ - τ) t₀)
      (hin : ∀ u ∈ Icc t t₀, W u ∈ closedBall (Z t₀) (2 * r)) : ‖W t - Z t₀‖ < 2 * r := by
    have hsub : Icc t t₀ ⊆ Icc (t₀ - τ) t₀ := Icc_subset_Icc_left ht.1
    have h1 := hdisp (shift F k t₀) 0 0 univ (Z t₀) (2 * r) t t₀ (192 * n / r + b) α (80 * n) W
      (by positivity) hα (by positivity) ht.2 isOpen_univ (fun _ _ ↦ trivial)
      ((hF.shift_univ t₀).mono subset_rfl (subset_univ _)) (fun u hu ↦ by
        rw [show 3 * (2 * r) = 6 * r by ring]
        exact (hrep u (hsub hu)).recentre) (hWc.mono hsub) hin fun u hu ↦ by
        have := hZ0 u (hsub hu)
        simpa [shift, W] using this
    rw [norm_zero, add_zero, hW0] at h1
    have h2 : t₀ - t ≤ L * r := by linarith [ht.1]
    have h3 : 0 ≤ t₀ - t := by linarith [ht.2]
    have h4 : 1 / α + (192 * n / r + b) + ((80 * n : ℕ) : ℝ) / (2 * r) ≤ η + b := by linarith
    have h5 : A * ((1 / α + (192 * n / r + b) + ((80 * n : ℕ) : ℝ) / (2 * r)) * (t₀ - t)) ≤
        r / 2 := by
      calc _ ≤ A * ((η + b) * (L * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h4 h2 h3 (by positivity)) hA.le
        _ = (A * η * L + A * b * L) * r := by ring
        _ ≤ (1 / 4 + 1 / 4) * r := mul_le_mul_of_nonneg_right (add_le_add hη2 hb2) hr0.le
        _ = _ := by ring
    have h6 : η * (2 * r) ≤ r := by nlinarith
    rw [mul_add] at h1
    linarith
  have hconf := confined_back (Z := W) (c := Z t₀) (ρ := 2 * r) hWc
    (by rw [hW0, sub_self, norm_zero]; positivity) fun t ht hin ↦ (hstep t ht hin).ne
  have h1 := mem_closedBall_iff_norm.mp (hconf (t₀ - τ) ⟨le_rfl, by linarith⟩)
  convert h1 using 2
  simp only [W]
  push_cast
  ring

end MMSE.Bounded
