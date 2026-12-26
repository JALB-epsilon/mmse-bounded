import Bounded.Hit

/-! Lower bound for the time spent near a good height before it is reached. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

variable {k k₀ k₁ c κ A J E R N : ℝ} {g G : ℂ → ℂ → ℂ}

theorem hit_rate {C K ε ρ r t τ R N : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : 0 < ε) (ht : 0 < t)
    (hr : t ≤ r) (hρ : ρ = ε * r) (hρR : ρ ≤ R / 50) (hR : 64 ≤ R) (hN : 0 ≤ N) (hτ : 0 ≤ τ)
    (h : ρ ≤ C * (1 + K * N * log (2 + ρ) / ρ) * τ) :
    ρ ≤ C * (1 + K / ε) * (1 + N * log R / t) * τ := by
  have hr0 : 0 < r := ht.trans_le hr
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hlog : 0 ≤ log R := log_nonneg (by linarith)
  have h1 : K * N * log (2 + ρ) / ρ ≤ K / ε * (N * log R / t) := by
    have e1 : log (2 + ρ) ≤ log R := log_le_log (by positivity) (by linarith)
    calc _ ≤ K * N * log R / (ε * t) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left e1 (by positivity))
            (by positivity) ?_
          rw [hρ]; exact mul_le_mul_of_nonneg_left hr hε.le
      _ = _ := by field_simp
  have h2 : 0 ≤ N * log R / t := by positivity
  have h3 : 0 ≤ K / ε := by positivity
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hτ)
  rw [mul_assoc C (1 + K / ε)]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith

/-- The case of a zero in the common region. -/
theorem hit_pair (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k c κ A J E R N K ρ t' t : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ →
      Half k c κ A J E R N g → Half k c κ A J E R N G → 1 ≤ K * N → C * (K * N) ≤ ρ → t' ≤ t →
      (∀ s ∈ Icc t' t, Sized (g s) (Z t) ρ 0 (K * N) ∧ Sized (refl G s) (Z t) ρ 0 (K * N)) →
      ContinuousOn Z (Icc t' t) → (∀ s ∈ Icc t' t, both k g G s (Z s) = 0) →
      (∀ s ∈ Icc t' t, Z s ∈ closedBall (Z t) ρ) → ρ = ‖Z t' - Z t‖ →
      ρ ≤ C * (1 + K * N * log (2 + ρ) / ρ) * (t - t') := by
  obtain ⟨C, hC, hexit⟩ := exists_exit hk₀ hk₁
  refine ⟨C, hC, fun k c κ A J E R N K ρ t' t g G Z hk hk' h h' hM hs htt hsz hZ hZ0 hin hd ↦ ?_⟩
  have hρ : 0 < ρ := by nlinarith
  exact hexit g (refl G) univ (Z t) k ρ t' t (K * N) Z hk hk' hM hs htt isOpen_univ
    (fun _ _ ↦ trivial) (h.heat.mono subset_rfl (subset_univ _))
    (h'.heat_refl.mono subset_rfl (subset_univ _)) (fun s hs ↦ ⟨0, 0, hsz s hs⟩) hZ hin hZ0
    (by linarith)

/-- The case of a zero on the side of the first half. -/
theorem hit_solo (hk₁ : 0 < k₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k c κ A J E R N K ρ t' t : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ), 0 < k → k ≤ k₁ →
      Half k c κ A J E R N g → Half k c κ A J E R N G → 1 ≤ K * N → C * (K * N) ≤ ρ → t' ≤ t →
      (∀ s ∈ Icc t' t, Sized (solo k g G s) (Z t) ρ 0 (K * N)) →
      ContinuousOn Z (Icc t' t) → (∀ s ∈ Icc t' t, both k g G s (Z s) = 0) →
      (∀ s ∈ Icc t' t, Z s ∈ closedBall (Z t) ρ) → ρ = ‖Z t' - Z t‖ →
      ρ ≤ C * (1 + K * N * log (2 + ρ) / ρ) * (t - t') := by
  obtain ⟨C, hC, hexit⟩ := exists_exit_single hk₁
  refine ⟨C, hC, fun k c κ A J E R N K ρ t' t g G Z hk hk' h h' hM hs htt hsz hZ hZ0 hin hd ↦ ?_⟩
  have hρ : 0 < ρ := by nlinarith
  exact hexit (solo k g G) k 0 univ (Z t) ρ t' t (K * N) Z
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hk.le]) hM hs htt isOpen_univ
    (fun _ _ ↦ trivial) ((h.heat_solo h').mono subset_rfl (subset_univ _))
    (fun s hs ↦ ((hsz s hs).represented hρ (by linarith)).mono (by linarith) le_rfl le_rfl) hZ hin
    (fun s hs ↦ solo_eq_zero (hZ0 s hs)) (by linarith)

/-- Sizes when the zero is in the common region. -/
theorem Half.sizes_pair (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G)
    {r ρ t s D : ℝ} {w : ℂ} {n : ℕ} (hc : 0 ≤ c) (hk0 : 0 ≤ k) (hk' : k ≤ k₁) (hk₁ : 0 ≤ k₁)
    (hA : (k₁ + 5) * r ≤ A * R) (hs : s ∈ Icc 0 (J * R)) (hst : t - ρ ≤ s) (hst' : s ≤ t)
    (hr : r = t + |w.re|) (hr0 : 0 < r) (hrR : r ≤ 2 * R) (him : |w.im| ≤ A * R / 20)
    (hρ : 0 < ρ) (hρr : 32 * ρ ≤ r) (hmar : (c + 32) * ρ * (2 + c) ≤ c * r) (hN : 1 ≤ N)
    (hD : 1 ≤ D) (hc1 : (2 * D + 6) * N ≤ r)
    (hg : w.im ∉ badHeights (g 0) (A * R) (k₁ + 3) (2 * R) (D * N))
    (hG : w.im ∉ badHeights (G 0) (A * R) (k₁ + 3) (2 * R) (D * N))
    (h1 : |w.re| ≤ c * t / 2) (hnr : (k₁ + 7) * r ≤ 3 * ρ * n) :
    Sized (g s) w ρ 0 (245 ^ n * ((D + 2) * N)) ∧
      Sized (refl G s) w ρ 0 (245 ^ n * ((D + 2) * N)) := by
  have habs := abs_nonneg w.re
  have ht : 0 ≤ t := hs.1.trans hst'
  have hsr : s ≤ r := by linarith
  have hDN : N ≤ D * N := le_mul_of_one_le_left (by linarith) hD
  have hbig : 2 * (N + D * N + 2) ≤ r := by linarith
  have hA4 : (k₁ + 4) * r ≤ A * R := by linarith
  obtain ⟨q, a1, a2, a3, a4⟩ := h.low_point hk0 hk' hs hr0 hsr hrR him hg hbig hA4
  obtain ⟨q', b1, b2, b3, b4⟩ := h'.low_point hk0 hk' hs hr0 hsr hrR him hG hbig hA4
  have hw : exp (-((D + 2) * N)) ≤ exp (-(D * N + 1)) := exp_le_exp.mpr (by linarith)
  have e1 : (c + 32) * ρ ≤ c * t / 2 := by
    have e0 : c * |w.re| ≤ c * (c * t / 2) := mul_le_mul_of_nonneg_left h1 hc
    have e2 : c * r ≤ c * t / 2 * (2 + c) := by rw [hr]; linarith
    exact le_of_mul_le_mul_right (hmar.trans e2) (by linarith)
  have e3 := mul_le_mul_of_nonneg_left hst hc
  exact h.sized_hit_pair h' n hc hs hρ hρr (by linarith) (by linarith) hA (by linarith)
    (by linarith) hk₁ ⟨a1, a2, a3, hw.trans a4⟩ ⟨b1, b2, b3, hw.trans b4⟩ hnr

/-- Sizes when the zero is on the side of the first half. -/
theorem Half.sizes_side (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G)
    {r ρ t s D : ℝ} {w : ℂ} {n : ℕ} (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hk0 : 0 ≤ k) (hk' : k ≤ k₁)
    (hk₁ : 0 ≤ k₁) (hA : (k₁ + 5) * r ≤ A * R) (hs : s ∈ Icc 0 (J * R)) (hst' : s ≤ t)
    (hr : r = t + w.re) (hr0 : 0 < r) (hrR : r ≤ 2 * R) (him : |w.im| ≤ A * R / 20)
    (hρ : 0 < ρ) (hρr : 32 * ρ ≤ r) (hmar : (c + 32) * ρ * (2 + c) ≤ c * r) (hN : 1 ≤ N)
    (hD : 1 ≤ D) (hc1 : (2 * D + 6) * N ≤ r) (hc2 : (D + 4) * N ≤ κ * r)
    (hg : w.im ∉ badHeights (g 0) (A * R) (k₁ + 3) (2 * R) (D * N))
    (h1 : c * t / 2 < w.re) (hnr : (k₁ + 7) * r ≤ 3 * ρ * n) :
    Sized (solo k g G s) w ρ 0 (245 ^ n * ((D + 2) * N)) := by
  have ht : 0 ≤ t := hs.1.trans hst'
  have hre : 0 ≤ w.re := le_trans (by positivity) h1.le
  have hDN : N ≤ D * N := le_mul_of_one_le_left (by linarith) hD
  obtain ⟨q, a1, a2, a3, a4⟩ := h.low_point hk0 hk' hs hr0 (by linarith) hrR him hg
    (by linarith) (by linarith)
  have hcρ : 0 ≤ c * ρ := by positivity
  have e3 : (c + 32) * ρ ≤ w.re := by
    have e2 : c * r ≤ w.re * (2 + c) := by rw [hr]; linarith
    exact le_of_mul_le_mul_right (hmar.trans e2) (by linarith)
  have h3 := h.sized_hit_solo h' (L := (D + 2) * N - 2) (w := w) (q := q) n hc hκ hs hρ hρr
    (by linarith) (by linarith) hA (by linarith) (by linarith) hk₁ (by linarith)
    ⟨a1, a2, a3, (exp_le_exp.mpr (by linarith)).trans a4⟩ hnr
  rwa [sub_add_cancel] at h3

set_option maxHeartbeats 1000000 in
/-- A good height is not reached too fast. -/
theorem hit_time {D : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hc : 0 < c) (hκ : 0 < κ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k A J E R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (t : ℝ), k₀ ≤ k → k ≤ k₁ →
      40 * (k₁ + 3) ≤ A → Half k c κ A J E R N g → Half k c κ A J E R N G → 64 ≤ R → 1 ≤ N →
      0 < t → t ≤ J * R → t + |(Z t).re| ≤ 2 * R → |(Z t).im| ≤ 2 * R → ContinuousOn Z (Icc 0 t) →
      (∀ s ∈ Icc (0 : ℝ) t, both k g G s (Z s) = 0) → C * N ≤ t →
      (Z t).im ∉ badHeights (g 0) (A * R) (k₁ + 3) (2 * R) (D * N) →
      (Z t).im ∉ badHeights (G 0) (A * R) (k₁ + 3) (2 * R) (D * N) →
      (Z 0).im + R / 50 < (Z t).im →
      ∃ ℓ, 0 < ℓ ∧ ℓ ≤ R / 50 ∧ ∃ t' ∈ Icc 0 t, (Z t).im - ℓ ≤ (Z t').im ∧
        ℓ ≤ C * (1 + N * log R / t) * (t - t') := by
  obtain ⟨C₁, hC₁, hpair⟩ := hit_pair hk₀ hk₁
  obtain ⟨C₂, hC₂, hsolo⟩ := hit_solo hk₁
  set ε := min (1 / 100) (c / ((2 + c) * (c + 32))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 100 := min_le_left _ _
  have hεc : (c + 32) * ε * (2 + c) ≤ c := by
    have : ε ≤ c / ((2 + c) * (c + 32)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set n := ⌈(k₁ + 7) / (3 * ε)⌉₊ with hn
  have hn' : k₁ + 7 ≤ 3 * ε * n := by
    have := Nat.le_ceil ((k₁ + 7) / (3 * ε))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  set K : ℝ := 245 ^ n * (D + 2) with hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 245 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hK0 : 0 < K := by linarith
  set Ce := max C₁ C₂ with hCe
  have hCe1 : 1 ≤ Ce := hC₁.trans (le_max_left _ _)
  have hKε : 0 < K / ε := by positivity
  have hDκ : 0 < (D + 4) / κ := by positivity
  have hCeK : Ce ≤ Ce * (1 + K / ε) := le_mul_of_one_le_right (by linarith) (by linarith)
  set C := (2 * D + 6) + (D + 4) / κ + Ce * (1 + K / ε) with hC
  refine ⟨C, by linarith, fun k A J E R N g G Z t hk hk' hA h h' hR hN ht htJ hre him hZ hZ0 hCt
    hg hG h0 ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hN0 : 0 < N := by linarith
  have hk0 : 0 < k := hk₀.trans_le hk
  set r := t + |(Z t).re| with hr
  have habs := abs_nonneg (Z t).re
  have htr : t ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set ρ := ε * r with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R / 50 := by nlinarith
  have hCr : C * N ≤ r := hCt.trans htr
  have hc1 : (2 * D + 6) * N ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hN0.le) hCr; linarith
  have hc2 : (D + 4) * N ≤ κ * r := by
    have : (D + 4) / κ * N ≤ r := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hN0.le) hCr; linarith
    calc _ = κ * ((D + 4) / κ * N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hκ.le
  have hc3 : Ce * (K * N) ≤ ρ := by
    have : Ce * (K / ε) * N ≤ r := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hN0.le) hCr
      nlinarith
    calc _ = ε * (Ce * (K / ε) * N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hε0.le
  have hKN : 1 ≤ K * N := one_le_mul_of_one_le_of_one_le hK1 hN
  have hKN0 : 0 ≤ K * N := by linarith
  have hZ0' : ρ < ‖Z 0 - Z t‖ := by
    have h1 := (neg_le_abs _).trans (Complex.abs_im_le_norm (Z 0 - Z t))
    rw [Complex.sub_im] at h1
    linarith
  obtain ⟨t', ht', hin, hend⟩ := last_piece ht.le hρ0 hZ hZ0'
  have ht'0 : 0 ≤ t' := (le_max_left _ _).trans ht'.1
  have hsub : Icc t' t ⊆ Icc 0 t := Icc_subset_Icc_left ht'0
  have hτ : 0 ≤ t - t' := sub_nonneg.mpr ht'.2
  refine ⟨ρ, hρ0, hρR, t', ⟨ht'0, ht'.2⟩, ?_, ?_⟩
  · have h1 := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans
      (mem_closedBall_iff_norm.mp (hin t' (left_mem_Icc.mpr ht'.2))))
    rw [Complex.sub_im] at h1
    linarith
  have hlog : 0 ≤ N * log R / t :=
    div_nonneg (mul_nonneg hN0.le (log_nonneg (by linarith))) ht.le
  have hCfin {x : ℝ} (hx : x ≤ Ce * (1 + K / ε) * (1 + N * log R / t) * (t - t')) :
      x ≤ C * (1 + N * log R / t) * (t - t') :=
    hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hτ)
  rcases hend with hend | hend
  · refine hCfin (hend.trans (le_mul_of_one_le_left hτ ?_))
    exact one_le_mul_of_one_le_of_one_le (hCe1.trans hCeK) (by linarith)
  -- the path leaves the disc
  have hrate {C' : ℝ} (hC' : 1 ≤ C') (hle : C' ≤ Ce)
      (hx : ρ ≤ C' * (1 + K * N * log (2 + ρ) / ρ) * (t - t')) :
      ρ ≤ C * (1 + N * log R / t) * (t - t') := by
    refine hCfin (hit_rate (by linarith) hK0.le hε0 ht htr hρ hρR hR hN0.le hτ (hx.trans ?_))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle ?_) hτ
    have : 0 ≤ log (2 + ρ) := log_nonneg (by linarith)
    positivity
  have hAr : (k₁ + 5) * r ≤ A * R := by nlinarith
  have hnr : (k₁ + 7) * r ≤ 3 * ρ * n := by
    calc _ ≤ 3 * ε * n * r := mul_le_mul_of_nonneg_right hn' hr0.le
      _ = _ := by rw [hρ]; ring
  have hρr : 32 * ρ ≤ r := by nlinarith
  have him20 : |(Z t).im| ≤ A * R / 20 := by nlinarith
  have hKeq : K * N = 245 ^ n * ((D + 2) * N) := by rw [hK]; ring
  have hmar : (c + 32) * ρ * (2 + c) ≤ c * r := by
    calc _ = (c + 32) * ε * (2 + c) * r := by rw [hρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεc hr0.le
  rcases le_or_gt |(Z t).re| (c * t / 2) with h1 | h1
  · refine hrate hC₁ (le_max_left _ _) (hpair k c κ A J E R N K ρ t' t g G Z hk hk' h h' hKN
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hKN0).trans hc3) ht'.2 (fun s hs ↦ ?_)
      (hZ.mono hsub) (fun s hs ↦ hZ0 s (hsub hs)) hin hend)
    rw [hKeq]
    exact h.sizes_pair h' hc.le hk0.le hk' hk₁.le hAr ⟨ht'0.trans hs.1, hs.2.trans htJ⟩
      (((le_max_right _ _).trans ht'.1).trans hs.1) hs.2 hr hr0 hre him20 hρ0 hρr hmar hN hD hc1
      hg hG h1 hnr
  -- the side of one half
  have hside {f F : ℂ → ℂ → ℂ} (hf : Half k c κ A J E R N f) (hF : Half k c κ A J E R N F)
      {W : ℝ → ℂ} (hWi : (W t).im = (Z t).im) (hWr : (W t).re = |(Z t).re|)
      (hgood : (Z t).im ∉ badHeights (f 0) (A * R) (k₁ + 3) (2 * R) (D * N)) {s : ℝ}
      (hs : s ∈ Icc t' t) : Sized (solo k f F s) (W t) ρ 0 (K * N) := by
    rw [hKeq]
    exact hf.sizes_side hF hc.le hκ.le hk0.le hk' hk₁.le hAr ⟨ht'0.trans hs.1, hs.2.trans htJ⟩
      hs.2 (by rw [hWr]) hr0 hre (by rwa [hWi]) hρ0 hρr hmar hN hD hc1 hc2 (by rwa [hWi])
      (by rwa [hWr]) hnr
  have hc4 := (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hKN0).trans hc3
  rcases le_total 0 (Z t).re with h2 | h2
  · exact hrate hC₂ (le_max_right _ _) (hsolo k c κ A J E R N K ρ t' t g G Z hk0 hk' h h' hKN hc4
      ht'.2 (fun s hs ↦ hside h h' rfl (abs_of_nonneg h2).symm hg hs) (hZ.mono hsub)
      (fun s hs ↦ hZ0 s (hsub hs)) hin hend)
  · have hnorm (a b : ℂ) : ‖-conj a - -conj b‖ = ‖a - b‖ := by
      rw [neg_sub_neg, ← map_sub, RCLike.norm_conj, norm_sub_rev]
    exact hrate hC₂ (le_max_right _ _) (hsolo k c κ A J E R N K ρ t' t G g (fun s ↦ -conj (Z s))
      hk0 hk' h' h hKN hc4 ht'.2 (fun s hs ↦ hside (W := fun s ↦ -conj (Z s)) h' h (by simp)
        (by simp [abs_of_nonpos h2]) hG hs)
      (Complex.continuous_conj.comp_continuousOn (hZ.mono hsub)).neg
      (fun s hs ↦ h.both_swap h' (hZ0 s (hsub hs)))
      (fun s hs ↦ by
        rw [mem_closedBall_iff_norm, hnorm]; exact mem_closedBall_iff_norm.mp (hin s hs))
      (by rw [hnorm]; exact hend))

end MMSE.Bounded
