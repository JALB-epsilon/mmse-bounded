import Bounded.Half
import Bounded.Confine
import Bounded.Displace
import Bounded.ExitTime

/-! Zeros of the whole solution move slowly for a time `R / log R`. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

theorem slow_numeric {A P η : ℝ} (hA : 0 < A) (hP : 0 < P) (hη : 0 < η) : ∃ c₁ R₀ : ℝ, 0 < c₁ ∧
    3 ≤ R₀ ∧ ∀ (R τ b : ℝ) (N : ℕ), R₀ ≤ R → 0 ≤ τ → τ ≤ c₁ * R / log R → N ≤ P * R → b ≤ P →
    ∃ α : ℝ, 0 < α ∧ A * ((1 / α + b + N / (2 * R)) * τ + N * α * log (1 + A * (2 * R) / α))
      ≤ η * R := by
  set δ := η / (6 * A * P) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨η / (2 * A * (1 / δ + 2 * P)), max 3 (1 + 2 * A / δ), by positivity, le_max_left _ _,
    fun R τ b N hR hτ hτ' hN hb ↦ ?_⟩
  have hR3 : 3 ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 + 2 * A / δ ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hl1 : 1 ≤ log R := by
    rw [le_log_iff_exp_le hR0]; linarith [exp_one_lt_d9]
  have hl0 : 0 < log R := by linarith
  have hlR : log R ≤ R := (log_le_sub_one_of_pos hR0).trans (by linarith)
  refine ⟨δ / log R, by positivity, ?_⟩
  have h1 : (1 / (δ / log R) + b + N / (2 * R)) * τ ≤ η / (2 * A) * R := by
    have e1 : N / (2 * R) ≤ P := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e2 : 1 / (δ / log R) + b + N / (2 * R) ≤ (1 / δ + 2 * P) * log R := by
      have : 1 / (δ / log R) = 1 / δ * log R := by field_simp
      rw [this]; nlinarith
    calc _ ≤ (1 / δ + 2 * P) * log R * (η / (2 * A * (1 / δ + 2 * P)) * R / log R) :=
          mul_le_mul e2 hτ' hτ (by positivity)
      _ = _ := by field_simp
  have h2 : log (1 + A * (2 * R) / (δ / log R)) ≤ 3 * log R := by
    rw [show 3 * log R = log (R ^ 3) by rw [log_pow]; norm_num]
    refine log_le_log (by positivity) ?_
    have e1 : A * (2 * R) / (δ / log R) = 2 * A / δ * (R * log R) := by field_simp
    have e2 : R * log R ≤ R ^ 2 := by nlinarith
    have e3 : 2 * A / δ * (R * log R) ≤ 2 * A / δ * R ^ 2 :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hR1 (by positivity : 0 ≤ R ^ 2)]
  have h3 : N * (δ / log R) * log (1 + A * (2 * R) / (δ / log R)) ≤ η / (2 * A) * R := by
    calc _ ≤ P * R * (δ / log R) * (3 * log R) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hN (by positivity)) h2
            (log_nonneg ?_) (by positivity)
          have : 0 ≤ A * (2 * R) / (δ / log R) := by positivity
          linarith
      _ = _ := by rw [hδ]; field_simp; ring
  calc _ ≤ A * (η / (2 * A) * R + η / (2 * A) * R) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h3) hA.le
    _ = _ := by field_simp; ring

/-- Displacement at the very beginning of a passage. -/
theorem slow_start {E k₁ η : ℝ} (hE : 0 ≤ E) (hk₁ : 0 < k₁) (hη : 0 < η) : ∃ c₁ R₀ : ℝ, 0 < c₁ ∧
    3 ≤ R₀ ∧ ∀ (k c κ A J R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (t₁ : ℝ), 0 < k → k ≤ k₁ →
      Half k c κ A J E R N g → Half k c κ A J E R N G → R₀ ≤ R → N ≤ R → 0 ≤ t₁ →
      t₁ ≤ c₁ * R / log R → t₁ ≤ J * R → ContinuousOn Z (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, ‖Z t‖ ≤ 2 * R) → (∀ t ∈ Icc (0 : ℝ) t₁, both k g G t (Z t) = 0) →
      ‖Z 0 - Z t₁‖ ≤ η * R := by
  obtain ⟨A₁, hA₁, hmove⟩ := exists_displacement
  set P := 64 * k₁ + 65 * E + 1 with hP
  have hP1 : 1 ≤ P := by linarith [hk₁.le]
  obtain ⟨c₁, R₀, hc₁, hR₀, hnum⟩ := slow_numeric (P := 12 * P) hA₁ (by linarith) hη
  refine ⟨c₁, R₀, hc₁, hR₀, fun k c κ A J R N g G Z t₁ hk hk' h h' hR hNR ht₁ ht ht' hZ hZb hZ0 ↦ ?_⟩
  have hR3 : 3 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have hPR : 0 < P * R := by positivity
  have hsz (t : ℝ) (hs : t ∈ Icc 0 t₁) : Sized (both k g G t) 0 (2 * R) 0 (P * R) := by
    have htJ : t ∈ Icc 0 (J * R) := ⟨hs.1, hs.2.trans ht'⟩
    refine ⟨(h.heat_both h').joint.space t trivial |>.mono (subset_univ _), fun z hz ↦ ?_,
      0, mem_closedBall_self (by positivity), ?_⟩
    · have hz' : ‖z‖ ≤ 64 * R := by linarith [mem_ball_zero_iff.mp hz]
      have e1 {a : ℂ} (ha : ‖a‖ = k) : ‖Complex.exp (a * z)‖ ≤ exp (64 * k₁ * R) := by
        refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
        rw [norm_mul, ha]
        calc k * ‖z‖ ≤ k₁ * (64 * R) := mul_le_mul hk' hz' (norm_nonneg _) hk₁.le
          _ = _ := by ring
      have e2 {f : ℂ → ℂ → ℂ} (hf : Half k c κ A J E R N f) {u : ℂ} (hu : ‖u‖ = ‖z‖) :
          ‖f t u‖ ≤ exp (65 * E * R) := by
        refine (hf.total t htJ u).trans (exp_le_exp.mpr ?_)
        rw [hu]
        calc E * (‖z‖ + R) ≤ E * (65 * R) := mul_le_mul_of_nonneg_left (by linarith) hE
          _ = _ := by ring
      have hkn : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk.le]
      have e3 : ‖both k g G t z‖ ≤ 2 * (exp (64 * k₁ * R) * exp (65 * E * R)) := by
        refine (norm_add_le _ _).trans ?_
        rw [two_mul, norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (e1 hkn) (e2 h rfl) (norm_nonneg _) (exp_pos _).le)
          (mul_le_mul (e1 (by rw [norm_neg, hkn])) (e2 h' (norm_neg z)) (norm_nonneg _)
            (exp_pos _).le)
      refine e3.trans ?_
      have e4 : (2 : ℝ) ≤ exp R := by
        have := add_one_le_exp R
        linarith
      calc _ ≤ exp R * (exp (64 * k₁ * R) * exp (65 * E * R)) :=
            mul_le_mul_of_nonneg_right e4 (by positivity)
        _ = _ := by rw [← exp_add, ← exp_add]; congr 1; rw [hP]; ring
    · have e1 := h.le_solo h' htJ 0
      rw [both_eq, mul_zero, Complex.exp_zero, one_mul, zero_sub]
      rw [Complex.ofReal_zero] at e1
      refine le_trans (exp_le_exp.mpr ?_) e1
      nlinarith
  have hN : (⌊10 * (P * R)⌋₊ : ℝ) ≤ 12 * P * R := (Nat.floor_le (by positivity)).trans (by nlinarith)
  obtain ⟨α, hα, hα'⟩ := hnum R t₁ (12 * P) ⌊10 * (P * R)⌋₊ hR ht₁ ht hN le_rfl
  have h1 := hmove (both k g G) 0 (-((k : ℂ) ^ 2 / 2)) univ 0 (2 * R) 0 t₁ (12 * P) α
    ⌊10 * (P * R)⌋₊ Z (by positivity) hα (by positivity) ht₁ isOpen_univ (fun _ _ ↦ trivial)
    ((h.heat_both h').mono subset_rfl (subset_univ _))
    (fun t hs ↦ ((hsz t hs).represented (by positivity) hPR).mono (by linarith) le_rfl
      (le_of_eq (by field_simp; ring))) hZ
    (fun t hs ↦ mem_closedBall_zero_iff.mpr (hZb t hs)) (by simpa using hZ0)
  rw [norm_zero, add_zero, sub_zero] at h1
  exact h1.trans hα'

/-- Many short steps. -/
theorem many_steps {φ : ℝ → ℝ} {a b ℓ β : ℝ} (hab : a ≤ b) (hℓ : 0 < ℓ) (hβ : 0 ≤ β)
    (h : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → s' - s ≤ ℓ → φ s' ≤ φ s + β) :
    φ b ≤ φ a + ((b - a) / ℓ + 1) * β := by
  have key (n : ℕ) : ∀ s ∈ Icc a b, s - a ≤ n * ℓ → φ s ≤ φ a + n * β := by
    induction n with
    | zero =>
      intro s hs hn
      have : s = a := le_antisymm (by simpa using hn) hs.1
      simp [this]
    | succ n ih =>
      intro s hs hn
      push_cast at hn ⊢
      set p := max a (s - ℓ) with hp
      have hpa : p ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hs.2])⟩
      have h1 := ih p hpa (by
        rcases max_choice a (s - ℓ) with h2 | h2
        · rw [hp, h2, sub_self]; positivity
        · rw [hp, h2]; linarith)
      have h2 := h p hpa s hs (max_le hs.1 (by linarith)) (by linarith [le_max_right a (s - ℓ)])
      linarith
  have h1 := key ⌈(b - a) / ℓ⌉₊ b (right_mem_Icc.mpr hab)
    (by rw [← div_le_iff₀ hℓ]; exact Nat.le_ceil _)
  have h2 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hℓ.le)
  nlinarith

end MMSE.Bounded
