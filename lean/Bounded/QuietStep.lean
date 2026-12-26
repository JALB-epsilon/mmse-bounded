import Bounded.Scene
import Bounded.SparseStep

/-! From few projected zeros to one step of the descent. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

variable {N : ℕ} {k₀ k T R₁ B K J Φ α β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
  {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ : ℝ}

/-- Few projected zeros of both factors near the position at the end of the interval. -/
def Quiet {N : ℕ} (α A ε k T : ℝ) (y₁ y₂ : ℝ → Fin N → ℝ) (Z : ℝ → ℂ) (i : ℝ × ℝ) : Prop :=
  ∀ t ∈ Icc (i.1 - 3 * i.2) i.1,
    ∑ j, push α (A * i.2) ((Z i.1).re + k * (t - T)) (y₁ t j) ≤ ε * i.2 ∧
    ∑ j, push α (A * i.2) ((Z i.1).re + (-k) * (t - T)) (y₂ t j) ≤ ε * i.2

/-- Returning from the moving coordinates. -/
theorem Represented.unshift {g : ℂ → ℂ → ℂ} {σ T t z : ℂ} {ρ b : ℝ} {n : ℕ}
    (h : Represented (shift g σ T t) (z + σ * (t - T)) ρ n b) : Represented (g t) z ρ n b := by
  have h1 : Represented (shift g σ T t) (z - -(σ * (t - T))) ρ n b := by
    rwa [sub_neg_eq_add]
  refine h1.recentre.congr fun w _ ↦ ?_
  unfold MMSE.Bounded.shift
  rw [sub_neg_eq_add, add_sub_cancel_right]

/-- Number and size, from few projected zeros. -/
theorem quiet_represented {ε₀ ε d ℛ : ℝ} (hα : 1 ≤ α) (hK : 0 < K) (hℛ : 1 ≤ ℛ) (hd : 1 ≤ d)
    (hε₀ : 0 ≤ ε₀) (hεK : ε₀ ≤ ε / K) (hB : B ≤ ε / 2) {G : ℂ → ℂ} {y : Fin N → ℝ}
    (hl : Listed G φ R₁ B y) (hφ : Coordinate φ L 0 (2 * R₁) K J Φ)
    (hφr : ∀ z ∈ closedBall (0 : ℂ) R₁, φ z = z.re) {w : ℂ}
    (hs : ∑ i, push α ((8 * ℛ + α) * d) w.re (y i) ≤ ε₀ * d) (hw : ‖w‖ + 4 * ℛ * d ≤ R₁) :
    Represented G w (4 * ℛ * d)
      ⌊ε₀ * d / (4 * α * log (1 + (8 * ℛ + α) * d / α))⌋₊ ε := by
  have hα0 : 0 < α := by linarith
  have hd0 : 0 < d := by linarith
  set r := (8 * ℛ + α) * d with hr
  have hrd : 8 * ℛ * d ≤ r := by rw [hr]; nlinarith
  have hαr : α ≤ r := by rw [hr]; nlinarith
  have hr0 : 0 < r := by linarith
  have hlog : 0 < log (1 + r / α) := log_pos (by
    have : 0 < r / α := by positivity
    linarith)
  refine (hl.nearby hφ hK hφr hα0 hαr hs (w := w) (ρ := 4 * ℛ * d) (fun z hz ↦ ?_) ?_).mono
    le_rfl le_rfl ?_
  · have h1 := (mem_ball_iff_norm.mp hz).le
    constructor
    · calc ‖z‖ = ‖w + (z - w)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    · rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (by linarith)
  · have h1 := Nat.lt_floor_add_one (ε₀ * d / (4 * α * log (1 + r / α)))
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  · have h1 : 3 / (4 * α * r) * (ε₀ * d) ≤ ε₀ / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : 3 * d ≤ α * r := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hε₀]
    have h2 : ε₀ * K ≤ ε := by rwa [le_div_iff₀ hK] at hεK
    calc _ = 2 * K * (3 / (4 * α * r) * (ε₀ * d)) + B := by ring
      _ ≤ 2 * K * (ε₀ / 4) + ε / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) hB
      _ ≤ _ := by linarith

theorem quiet_count {ε₀ d ℛ : ℝ} (hα : 1 ≤ α) (hℛ : 1 ≤ ℛ) (hd : 1 ≤ d) (hε₀ : 0 ≤ ε₀) :
    (⌊ε₀ * d / (4 * α * log (1 + (8 * ℛ + α) * d / α))⌋₊ : ℝ) * log (2 + d) ≤ ε₀ * d := by
  have hα0 : 0 < α := by linarith
  set q := (8 * ℛ + α) * d / α with hq
  have hqd : d ≤ q := by
    rw [hq, le_div_iff₀ hα0]; nlinarith
  have hlog : 0 < log (1 + q) := log_pos (by linarith)
  have h1 : log (2 + d) ≤ 2 * log (1 + q) := by
    have h2 : log ((1 + q) ^ 2) = 2 * log (1 + q) := by rw [log_pow]; norm_num
    rw [← h2]
    exact log_le_log (by linarith) (by nlinarith)
  have h2 := Nat.floor_le (show 0 ≤ ε₀ * d / (4 * α * log (1 + q)) by positivity)
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : (0 : ℝ) ≤ ⌊ε₀ * d / (4 * α * log (1 + q))⌋₊ := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  nlinarith [mul_nonneg h3 hlog.le]

/-- One step of the descent in terms of the projected zeros. -/
theorem exists_quiet_step {k₀ k₁ η ℛ α K : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hηk : 5 * η ≤ k₀) (hℛ : 1 ≤ ℛ) (hℛk : 6 * k₁ ≤ ℛ) (hα : 1 ≤ α)
    (hK : 0 < K) : ∃ ε : ℝ, 0 < ε ∧ ∀ ε₀ : ℝ, 0 ≤ ε₀ → ε₀ ≤ ε →
    ∀ {N : ℕ} {k T R₁ B J Φ β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
      {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ : ℝ},
      Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁ → k ≤ k₁ → B ≤ ε →
      ∀ (Z : ℝ → ℂ) (i : ℝ × ℝ), 1 ≤ i.2 → S₀ ≤ i.1 - 3 * i.2 → i.1 ≤ S₁ →
      Quiet α (8 * ℛ + α) ε₀ k T y₁ y₂ Z i →
      (∀ t ∈ Icc (i.1 - 3 * i.2) i.1, ‖Z i.1‖ + k * |t - T| + 4 * ℛ * i.2 ≤ R₁) →
      (∀ t ∈ Icc (i.1 - 3 * i.2) i.1, ∃ z ∈ ball (Z i.1) i.2, pair k g₁ g₂ t z ≠ 0) →
      ContinuousOn Z (Icc (i.1 - 3 * i.2) i.1) →
      (∀ t ∈ Icc (i.1 - 3 * i.2) i.1, pair k g₁ g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (i.1 - 3 * i.2) i.1, |(Z t).re - (Z i.1).re| ≤ 2 * η * i.2) →
      (∀ t ∈ Icc (i.1 - 2 * i.2) i.1, |(Z t).re - (Z i.1).re| ≤ η / 2 * i.2) ∧
        ∀ t ∈ Icc (i.1 - 3 * i.2) i.1, |(Z t).im - (Z i.1).im| ≤ η * i.2 := by
  obtain ⟨ε, hε, hstep⟩ := exists_sparse_step hk₀ hk₁ hη hη1 hηk hℛ hℛk
  refine ⟨min (min ε (ε / K)) (ε / 2), by positivity, fun ε₀ hε₀ hε₀' ↦ ?_⟩
  intro N k T R₁ B J Φ β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁ h hk hB Z ⟨τ, d⟩ hd h0 h1 hq hR hne hZ hZ0 hX
  dsimp only at *
  have e1 : ε₀ ≤ ε := hε₀'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε₀ ≤ ε / K := hε₀'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : B ≤ ε / 2 := hB.trans (min_le_right _ _)
  have hd0 : 0 < d := by linarith
  have hsub : Icc (τ - 3 * d) τ ⊆ Icc S₀ S₁ := Icc_subset_Icc h0 h1
  have hrep {g : ℂ → ℂ → ℂ} {σ : ℝ} (hσ : |σ| = k) {y : Fin N → ℝ} {t : ℝ}
      (ht : t ∈ Icc (τ - 3 * d) τ) (hl : Listed (shift g σ T t) φ R₁ B y)
      (hs : ∑ j, push α ((8 * ℛ + α) * d) ((Z τ).re + σ * (t - T)) (y j) ≤ ε₀ * d) :
      Represented (g t) (Z τ) (4 * ℛ * d)
        ⌊ε₀ * d / (4 * α * log (1 + (8 * ℛ + α) * d / α))⌋₊ ε := by
    have hre : (Z τ + σ * (t - T)).re = (Z τ).re + σ * (t - T) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    refine Represented.unshift (quiet_represented hα hK hℛ hd hε₀ e2 e3 hl h.coord h.re
      (by rw [hre]; exact hs) ?_)
    have h2 : ‖Z τ + σ * (t - T)‖ ≤ ‖Z τ‖ + k * |t - T| := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hσ]
    linarith [hR t ht]
  refine hstep g₁ g₂ k d τ ε _ Z h.k₀_le hk hd ((quiet_count hα hℛ hd hε₀).trans
    (mul_le_mul_of_nonneg_right e1 hd0.le)) hε.le le_rfl h.heat₁ h.heat₂
    (fun t ht ↦ hrep (abs_of_pos h.k_pos) ht (h.list₁ t (hsub ht)) (hq t ht).1)
    (fun t ht ↦ hrep (by rw [abs_neg, abs_of_pos h.k_pos]) ht (h.list₂ t (hsub ht)) (hq t ht).2)
    hne hZ hZ0 hX

end MMSE.Bounded
