import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choice of the scale in the displacement estimates. -/

noncomputable section
open Real

namespace MMSE.Bounded

theorem one_le_log_two_add {r : ℝ} (hr : 1 ≤ r) : 1 ≤ log (2 + r) := by
  rw [le_log_iff_exp_le (by linarith)]
  linarith [exp_one_lt_d9]

theorem log_scale_nonneg {A r α : ℝ} (hA : 0 < A) (hr : 0 < r) (hα : 0 < α) :
    0 ≤ log (1 + A * r / α) := log_nonneg (by
  have : 0 ≤ A * r / α := by positivity
  linarith)

theorem exit_log {A q l r M Λ : ℝ} (hA : 0 < A) (hq : q = 2 * A + 1) (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hM : 0 < M) (hMr : M ≤ r) (hΛ : 0 < Λ) (hΛr : Λ ≤ 2 * r) :
    log (1 + A * l ^ 2 * (M * Λ)) ≤ 2 * log (2 + r) + 2 * (q * l) := by
  have hq1 : 1 ≤ q := by linarith
  have hl0 : 0 < l := by linarith
  have hr0 : 0 < r := by linarith
  have e3 : M * Λ ≤ r * (2 * r) := mul_le_mul hMr hΛr hΛ.le hr0.le
  have e4 : r * (2 * r) ≤ 2 * (2 + r) ^ 2 := by nlinarith
  have e5 : A * l ^ 2 * (M * Λ) ≤ A * l ^ 2 * (2 * (2 + r) ^ 2) :=
    mul_le_mul_of_nonneg_left (e3.trans e4) (by positivity)
  have e6 : 1 ≤ l ^ 2 * (2 + r) ^ 2 := by
    have := mul_le_mul (one_le_pow₀ hl (n := 2)) (one_le_pow₀ (by linarith : 1 ≤ 2 + r) (n := 2))
      zero_le_one (by positivity)
    linarith
  have e7 : q * (l ^ 2 * (2 + r) ^ 2) ≤ q ^ 2 * (l ^ 2 * (2 + r) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have e2 : 1 + A * l ^ 2 * (M * Λ) ≤ (2 + r) ^ 2 * (q * l) ^ 2 := by
    calc _ ≤ l ^ 2 * (2 + r) ^ 2 + A * l ^ 2 * (2 * (2 + r) ^ 2) := add_le_add e6 e5
      _ = q * (l ^ 2 * (2 + r) ^ 2) := by rw [hq]; ring
      _ ≤ _ := e7
      _ = _ := by ring
  refine (log_le_log (by positivity) e2).trans ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  have e8 : log (q * l) ≤ q * l := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  push_cast
  linarith

theorem exit_rate {K Q l r M Λ b n : ℝ} (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hr : 0 < r) (hM : 0 < M)
    (hΛ : 1 ≤ Λ) (hb : b ≤ Q + K * M / r) (hn : n ≤ K * M) :
    l ^ 2 * (M * Λ / r) + b + n / r ≤ (l ^ 2 + 2 * K + Q) * (1 + M * Λ / r) := by
  have h4 : M / r ≤ M * Λ / r :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hM.le hΛ) hr.le
  have h0 : 0 < M / r := by positivity
  have e1 : n / r ≤ K * (M / r) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hn hr.le
  rw [mul_div_assoc] at hb
  generalize M * Λ / r = ν at *
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ K)
  have e3 : 0 ≤ Q * ν := mul_nonneg hQ (by linarith)
  have e4 := sq_nonneg l
  linarith

/-- Time needed for a displacement comparable to the scale. -/
theorem exit_numeric {K Q A : ℝ} (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r M b τ δ : ℝ) (N : ℕ), 1 ≤ r → 1 ≤ M → M ≤ r → 0 ≤ τ →
      (N : ℝ) ≤ K * M → b ≤ Q + K * M / r →
      (∀ α : ℝ, 0 < α → δ ≤ A * ((1 / α + b + N / r) * τ + N * α * log (1 + A * r / α))) →
      r / 2 ≤ δ → r ≤ C * (1 + M * log (2 + r) / r) * τ := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * A + 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 40 * A * K * (2 + 2 * q) + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hl1 : 1 ≤ l := by
    have : 0 ≤ 40 * A * K * (2 + 2 * q) := by positivity
    linarith
  have hl0 : 0 < l := by linarith
  refine ⟨4 * A * (l ^ 2 + 2 * K + Q), by positivity,
    fun r M b τ δ N hr hM hMr hτ hN hb hd hδ ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ1 := one_le_log_two_add hr
  have hΛr : log (2 + r) ≤ 2 * r :=
    (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog := exit_log hA hq hl1 hr hM0 hMr (by linarith) hΛr
  have hrate := exit_rate (l := l) hK hQ hr0 hM0 hΛ1 hb hN
  generalize log (2 + r) = Λ at *
  have hΛ0 : 0 < Λ := by linarith
  have hα0 : 0 < r / (l ^ 2 * (M * Λ)) := by positivity
  have h1 := hd _ hα0
  have h0 := log_scale_nonneg hA hr0 hα0
  have hαi : 1 / (r / (l ^ 2 * (M * Λ))) = l ^ 2 * (M * Λ / r) := by field_simp
  have e1 : A * r / (r / (l ^ 2 * (M * Λ))) = A * l ^ 2 * (M * Λ) := by field_simp
  rw [e1] at h0
  rw [hαi, e1] at h1
  have h2 : N * (r / (l ^ 2 * (M * Λ))) * log (1 + A * l ^ 2 * (M * Λ)) ≤
      K * (2 + 2 * q) / l * r := by
    calc _ ≤ K * M * (r / (l ^ 2 * (M * Λ))) * (2 * Λ + 2 * (q * l)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hN hα0.le) hlog h0 (by positivity)
      _ = K * r / l ^ 2 * ((2 * Λ + 2 * (q * l)) / Λ) := by field_simp
      _ ≤ K * r / l ^ 2 * ((2 + 2 * q) * l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hΛ0]
          have e1 : Λ ≤ l * Λ := le_mul_of_one_le_left hΛ0.le hl1
          have e2 : q * l ≤ q * l * Λ := le_mul_of_one_le_right (by positivity) hΛ1
          linarith
      _ = _ := by field_simp
  have h3 : A * (K * (2 + 2 * q) / l * r) ≤ r / 4 := by
    have e2 : A * K * (2 + 2 * q) / l ≤ 1 / 4 := by
      rw [div_le_iff₀ hl0, hl]
      have : 0 ≤ A * K * (2 + 2 * q) := by positivity
      linarith
    calc _ = A * K * (2 + 2 * q) / l * r := by ring
      _ ≤ 1 / 4 * r := mul_le_mul_of_nonneg_right e2 hr0.le
      _ = _ := by ring
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hrate hτ) h2) hA.le
  rw [mul_add] at h6
  have h7 : 4 * A * (l ^ 2 + 2 * K + Q) * (1 + M * Λ / r) * τ =
      4 * (A * ((l ^ 2 + 2 * K + Q) * (1 + M * Λ / r) * τ)) := by ring
  rw [h7]
  linarith

/-- Small displacement when the size bound is small compared with the scale. -/
theorem small_numeric {K A η : ℝ} (hK : 1 ≤ K) (hA : 0 < A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r M b : ℝ) (N : ℕ), 1 ≤ r → 1 ≤ M → C * (M * log (2 + r)) ≤ r →
      (N : ℝ) ≤ K * M → 0 ≤ b → b ≤ K * M / r → ∃ α : ℝ, 0 < α ∧
        1 / α + b + N / r ≤ η ∧ A * (N * α * log (1 + A * r / α)) ≤ η * r := by
  set α := 3 / η with hα
  have hα0 : 0 < α := by positivity
  set q := A / α + 1 with hq
  have hq1 : 1 ≤ q := by
    have : 0 < A / α := by positivity
    linarith
  refine ⟨3 * K / η + A * K * α * (q + 1) / η, by positivity,
    fun r M b N hr hM hs hN hb0 hb ↦ ⟨α, hα0, ?_, ?_⟩⟩
  all_goals
    have hr0 : 0 < r := by linarith
    have hM0 : 0 < M := by linarith
    have hΛ1 : 1 ≤ log (2 + r) := one_le_log_two_add hr
    set Λ := log (2 + r) with hΛ
    have hΛ0 : 0 < Λ := by linarith
    have p1 : 0 ≤ 3 * K / η * (M * Λ) := by positivity
    have p2 : 0 ≤ A * K * α * (q + 1) / η * (M * Λ) := by positivity
    rw [add_mul] at hs
  · have h1 : 1 / α = η / 3 := by rw [hα]; field_simp
    have h2 : K * M / r ≤ η / 3 := by
      rw [div_le_iff₀ hr0]
      have h3 : 3 * K / η * (M * Λ) ≤ r := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h3
      have h4 : K * M ≤ K * (M * Λ) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hM0.le hΛ1) (by linarith)
      linarith
    have h5 : (N : ℝ) / r ≤ K * M / r := div_le_div_of_nonneg_right hN hr0.le
    linarith
  · have h1 : log (1 + A * r / α) ≤ (q + 1) * Λ := by
      have e1 : 1 + A * r / α ≤ q * (2 + r) := by
        have : A * r / α = A / α * r := by ring
        rw [this, hq]
        have : 0 < A / α := by positivity
        nlinarith
      refine (log_le_log (by positivity) e1).trans ?_
      rw [log_mul (by positivity) (by positivity)]
      have e2 : log q ≤ q := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have e3 : q ≤ q * Λ := le_mul_of_one_le_right (by positivity) hΛ1
      linarith
    have h2 : A * (N * α * log (1 + A * r / α)) ≤ A * (K * M * α * ((q + 1) * Λ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hN hα0.le) h1
        (log_scale_nonneg hA hr0 hα0) (by positivity)) hA.le
    refine h2.trans ?_
    have h3 : A * K * α * (q + 1) / η * (M * Λ) ≤ r := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h3
    linarith

end MMSE.Bounded
