import Bounded.BoxMain
import Bounded.Cutoff
import Bounded.Sized
import Bounded.ExitTime

/-! Lemma `box` of the paper: motion of a zero on an interval comparable to the scale, from
bounds for the size of the two factors. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

/-- Projected zeros of one factor in moving coordinates. -/
theorem exists_listed {g : ℂ → ℂ → ℂ} {σ T S₀ S₁ R₁ M K : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
    (hg : Heat g σ 0 univ univ) (hR : 0 < R₁) (hM : 0 < M) (hK : 0 < K)
    (hφ : Coordinate φ L 0 (2 * R₁) K (K / R₁) (R₁ * K))
    (hσ : ∀ t ∈ Icc S₀ S₁, |σ| * |t - T| ≤ R₁)
    (hs : ∀ t ∈ Icc S₀ S₁, Sized (g t) 0 (2 / 3 * R₁) 0 M) :
    ∃ y : ℝ → Fin ⌊10 * M⌋₊ → ℝ,
      Swarm (K ^ 2) (K * (36 * M / R₁ + 2 * ⌊10 * M⌋₊ / R₁) + ⌊10 * M⌋₊ * (K / R₁ / 2))
        (R₁ * K) y S₀ S₁ ∧
      ∀ t ∈ Icc S₀ S₁, Listed (shift g σ T t) φ R₁ (36 * M / R₁ + 2 * ⌊10 * M⌋₊ / R₁) (y t) := by
  refine (hg.shift_univ T).exists_swarm hR (by positivity) (fun t ht ↦ ?_) hφ hK.le
    (by positivity) rfl
  have h1 := (hs t ht).represented (by positivity) hM
  have h2 : 24 * M / (2 / 3 * R₁) = 36 * M / R₁ := by field_simp; norm_num
  rw [h2] at h1
  refine h1.translate (s := σ * (t - T)) ?_
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [hσ t ht]

/-- The size of the lags in terms of the scale. -/
theorem lagSize_le {α H ℓ K D M : ℝ} (hα : 1 ≤ α) (hH : 0 ≤ H) (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K)
    (hD : 1 ≤ D) (hM : 0 < M) (hMD : M ≤ D) :
    0 ≤ lagSize ⌊10 * M⌋₊ α (H * D) (H * D + ℓ * D * K + 2 * α * ⌊10 * M⌋₊) (ℓ * D * K) ∧
    lagSize ⌊10 * M⌋₊ α (H * D) (H * D + ℓ * D * K + 2 * α * ⌊10 * M⌋₊) (ℓ * D * K) ≤
      40 * α * (log (1 + (2 * H + 2 * ℓ * K + 20 * α)) + 1) * (M * log (2 + D)) := by
  have hα0 : 0 < α := by linarith
  have hD0 : 0 < D := by linarith
  have hN : (⌊10 * M⌋₊ : ℝ) ≤ 10 * M := Nat.floor_le (by positivity)
  have hN0 : (0 : ℝ) ≤ ⌊10 * M⌋₊ := Nat.cast_nonneg _
  set n : ℝ := ((⌊10 * M⌋₊ : ℕ) : ℝ) with hn
  set q := 2 * H + 2 * ℓ * K + 20 * α with hq
  have hq0 : 0 < q := by positivity
  set u := (H * D + (H * D + ℓ * D * K + 2 * α * n) + ℓ * D * K) / α with hu
  have hu0 : 0 ≤ u := by positivity
  have huq : u ≤ q * D := by
    rw [hu, div_le_iff₀ hα0]
    have h1 : H * D + (H * D + ℓ * D * K + 2 * α * n) + ℓ * D * K ≤ q * D := by
      have : 2 * α * n ≤ 2 * α * (10 * D) := by gcongr; linarith
      rw [hq]; linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hα)
  have hlog0 : 0 ≤ log (1 + u) := log_nonneg (by linarith)
  have hlD := one_le_log_two_add hD
  have hlq : 0 ≤ log (1 + q) := log_nonneg (by linarith)
  have hlog : log (1 + u) ≤ (log (1 + q) + 1) * log (2 + D) := by
    calc log (1 + u) ≤ log ((1 + q) * (2 + D)) := log_le_log (by positivity) (by nlinarith)
      _ = log (1 + q) + log (2 + D) := log_mul (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  unfold lagSize
  constructor
  · positivity
  · calc n * (4 * α * log (1 + u)) ≤ 10 * M * (4 * α * ((log (1 + q) + 1) * log (2 + D))) := by
          gcongr
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Motion of a zero on an interval comparable to the scale. -/
theorem exists_box {k₀ k₁ η : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hηk : 32 * η ≤ k₀) : ∃ H C c : ℝ, 4 ≤ H ∧ 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k T D M : ℝ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ → 1 ≤ D → 0 < M →
      M * log (2 + D) ≤ c * D → Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - H * D) (T + H * D), ∀ z ∈ ball (0 : ℂ) (H * D),
        ‖g₁ t z‖ ≤ exp M ∧ ‖g₂ t z‖ ≤ exp M) →
      (∀ t ∈ Icc (T - H * D) (T + H * D), (∃ w ∈ closedBall (0 : ℂ) D, exp (-M) ≤ ‖g₁ t w‖) ∧
        ∃ w ∈ closedBall (0 : ℂ) D, exp (-M) ≤ ‖g₂ t w‖) →
      (∀ t ∈ Icc (T - 3 * D) T, ∃ z, pair k g₁ g₂ t z ≠ 0) →
      ContinuousOn Z (Icc (T - 3 * D) T) →
      (∀ t ∈ Icc (T - 3 * D) T, pair k g₁ g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * D) T, ‖Z t‖ ≤ η * D) →
      ∀ s ∈ Icc (T - D) T, ‖Z s - Z T‖ ≤ C * (M * log (2 + D)) := by
  obtain ⟨K, hK, hcoord⟩ := exists_coordinate Complex.reCLM
  obtain ⟨α, hα1, hα⟩ : ∃ α : ℝ, 1 ≤ α ∧ 2 * K ^ 2 ≤ k₀ * α := by
    refine ⟨max 1 (2 * K ^ 2 / k₀), le_max_left _ _, ?_⟩
    have h1 := le_max_right 1 (2 * K ^ 2 / k₀)
    rw [div_le_iff₀ hk₀] at h1
    linarith
  have hα0 : 0 < α := by linarith
  have hk₁0 : 0 < k₁ := by linarith
  obtain ⟨H, C, c, hH, hC, hc, hbox⟩ := exists_box_scene (κ := k₀ / 8) hk₀ hk₁ hη hη1 hηk hα1 hK
    (by positivity)
  obtain ⟨ℓ, hℓ2, hℓH, hℓk⟩ : ∃ ℓ : ℝ, 2 ≤ ℓ ∧ H ≤ ℓ ∧ k₁ * H ≤ ℓ := by
    have : 0 < k₁ * H := by positivity
    exact ⟨H + k₁ * H, by linarith, by linarith, by linarith⟩
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 40 * α * (log (1 + (2 * H + 2 * ℓ * K + 20 * α)) + 1) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    have : 0 ≤ log (1 + (2 * H + 2 * ℓ * K + 20 * α)) := log_nonneg (by
      have : 0 < 2 * H + 2 * ℓ * K + 20 * α := by positivity
      linarith)
    rw [hQ]; positivity
  refine ⟨22 * ℓ, C * (56 + Q), min 1 (min (c / 56) (k₀ / (244 * K))), by linarith,
    by positivity, by positivity, min_le_left _ _, ?_⟩
  intro g₁ g₂ k T D M Z hk hk' hD hM hMD h₁ h₂ hup hlow hne hZ hZ0 hZη s hs
  have hD0 : 0 < D := by linarith
  have hk0 : 0 < k := by linarith
  have hlD := one_le_log_two_add hD
  have hMlog : M ≤ M * log (2 + D) := le_mul_of_one_le_right hM.le hlD
  have m1 : M ≤ D := by
    refine hMlog.trans (hMD.trans ?_)
    exact mul_le_of_le_one_left hD0.le (min_le_left _ _)
  have m2 : 56 * M ≤ c * D := by
    have h3 := hMlog.trans (hMD.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hD0.le))
    linarith
  have m3 : 244 * K * M ≤ k₀ * D := by
    have h3 := hMlog.trans (hMD.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hD0.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨φ, L, hφ, hφre⟩ := hcoord 0 (ℓ * D) (by positivity)
  have hHD : H * D ≤ ℓ * D := mul_le_mul_of_nonneg_right hℓH hD0.le
  have hsubT : Icc (T - H * D) (T + H * D) ⊆ Icc (T - 22 * ℓ * D) (T + 22 * ℓ * D) := by
    have : 0 < ℓ * D := by positivity
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hkt {σ : ℝ} (hσ : |σ| = k) : ∀ t ∈ Icc (T - H * D) (T + H * D),
      |σ| * |t - T| ≤ ℓ * D := fun t ht ↦ by
    have h3 : |t - T| ≤ H * D := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [hσ]
    calc k * |t - T| ≤ k₁ * (H * D) := mul_le_mul hk' h3 (abs_nonneg _) hk₁0.le
      _ = k₁ * H * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hℓk hD0.le
  have hsized {g : ℂ → ℂ → ℂ} {a : ℂ} (hg : Heat g a 0 univ univ)
      (hu : ∀ t ∈ Icc (T - H * D) (T + H * D), ∀ z ∈ ball (0 : ℂ) (22 * ℓ * D), ‖g t z‖ ≤ exp M)
      (hw : ∀ t ∈ Icc (T - H * D) (T + H * D), ∃ w ∈ closedBall (0 : ℂ) D, exp (-M) ≤ ‖g t w‖) :
      ∀ t ∈ Icc (T - H * D) (T + H * D), Sized (g t) 0 (2 / 3 * (ℓ * D)) 0 M := fun t ht ↦ by
    refine ⟨(hg.joint.space t (mem_univ _)).mono (subset_univ _), fun z hz ↦ ?_, ?_⟩
    · rw [zero_add]
      refine hu t ht z (ball_subset_ball ?_ hz)
      have : 0 < ℓ * D := by positivity
      linarith
    · obtain ⟨w, hw, hw'⟩ := hw t ht
      refine ⟨w, closedBall_subset_closedBall ?_ hw, by rwa [zero_sub]⟩
      have : 2 * D ≤ ℓ * D := mul_le_mul_of_nonneg_right hℓ2 hD0.le
      linarith
  have h₂' : Heat g₂ ((-k : ℝ) : ℂ) 0 univ univ := by rw [Complex.ofReal_neg]; exact h₂
  have hR0 : 0 < ℓ * D := by positivity
  obtain ⟨y₁, w₁, l₁⟩ := exists_listed (T := T) (S₀ := T - H * D) (S₁ := T + H * D) h₁ hR0 hM hK hφ
    (hkt (abs_of_pos hk0)) (hsized h₁ (fun t ht z hz ↦ (hup t (hsubT ht) z hz).1)
      fun t ht ↦ (hlow t (hsubT ht)).1)
  obtain ⟨y₂, w₂, l₂⟩ := exists_listed (T := T) (S₀ := T - H * D) (S₁ := T + H * D) h₂' hR0 hM hK
    hφ (hkt (by rw [abs_neg, abs_of_pos hk0]))
    (hsized h₂ (fun t ht z hz ↦ (hup t (hsubT ht) z hz).2) fun t ht ↦ (hlow t (hsubT ht)).2)
  have hN : (⌊10 * M⌋₊ : ℝ) ≤ 10 * M := Nat.floor_le (by positivity)
  have hN0 : (0 : ℝ) ≤ ⌊10 * M⌋₊ := Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 36 * M / (ℓ * D) + 2 * ⌊10 * M⌋₊ / (ℓ * D) := ⟨_, rfl⟩
  rw [← hB] at w₁ w₂ l₁ l₂
  have hDℓ : D ≤ ℓ * D := le_mul_of_one_le_left hD0.le (by linarith)
  have hBD : B * D ≤ 56 * M := by
    rw [hB, ← add_div, div_mul_eq_mul_div, div_le_iff₀ hR0]
    exact mul_le_mul (by linarith) hDℓ hD0.le (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hNK : (⌊10 * M⌋₊ : ℝ) * (K / (ℓ * D) / 2) * D ≤ 5 * M * K := by
    calc _ = ⌊10 * M⌋₊ * K * D / (ℓ * D) / 2 := by ring
      _ ≤ 10 * M * K / 2 := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          rw [div_le_iff₀ hR0]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hN hK.le) hDℓ hD0.le (by positivity)
      _ = _ := by ring
  have hβ : K * B + ⌊10 * M⌋₊ * (K / (ℓ * D) / 2) ≤ k₀ / 4 := by
    rw [← mul_le_mul_iff_left₀ hD0]
    have h3 : K * (B * D) ≤ K * (56 * M) := mul_le_mul_of_nonneg_left hBD hK.le
    linarith
  have hscene : Scene k₀ k T (ℓ * D) B K (K / (ℓ * D)) (ℓ * D * K) α
      (K * B + ⌊10 * M⌋₊ * (K / (ℓ * D) / 2)) (k₀ / 8) (H * D)
      (H * D + ℓ * D * K + 2 * α * ⌊10 * M⌋₊) φ L g₁ g₂ y₁ y₂ (T - H * D) (T + H * D) := by
    refine ⟨hk₀, hk, hα1, hK, hB0, by linarith, by positivity, by positivity, ?_, le_rfl, hφ,
      fun z hz ↦ ?_, h₁, h₂, w₁, w₂, l₁, l₂⟩
    · have : K ^ 2 / (4 * α) ≤ k₀ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · rw [hφre z hz, sub_zero]; rfl
  obtain ⟨l0, l1⟩ := lagSize_le (H := H) (ℓ := ℓ) (K := K) hα1 (by linarith) hℓ0.le hK.le hD hM m1
  have hBc : B ≤ c := by
    rw [← mul_le_mul_iff_left₀ hD0]; exact hBD.trans m2
  refine (hbox Z hscene hk' hD hBc hHD le_rfl l0 hne hZ hZ0 hZη s hs).trans ?_
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← hQ] at l1
  linarith

end MMSE.Bounded
