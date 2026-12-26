import Motion.Kernel

/-! Choice of scale from the largest observed displacement. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {n a D τ A B : ℝ}

theorem log_budget (hn : 1 ≤ n) :
    log (1 + 256 * n * log (n + 2)) ≤ 8 * log (n + 2) := by
  have hn' : 0 < n := by linarith
  have hl : 0 < log (n + 2) := log_pos (by linarith)
  have h₁ := log_le_sub_one_of_pos (show 0 < n + 2 by positivity)
  have h₂ : 257 ≤ (n + 2) ^ 6 := by
    calc
      _ ≤ (3 : ℝ) ^ 6 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have h₃ : 1 + 256 * n * log (n + 2) ≤ (n + 2) ^ 8 := by
    apply le_trans _ (show (n + 2)^6 * (n + 2)^2 ≤ (n + 2)^8 from le_of_eq (by ring))
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h₁ hn'.le]
  have ht := log_le_log (by positivity) h₃
  rwa [log_pow, Nat.cast_ofNat] at ht

/-- Choose the smoothing scale using the observed displacement. -/
theorem optimize (hn : 1 ≤ n) (ht : 0 ≤ τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ a > 0, D ≤ (A / (4 * a) + B) * τ + 4 * n * a * log (1 + 2 * D / a)) :
    D ≤ 2 * B * τ + 8 * √(A * n * log (n + 2) * τ) := by
  have h₀ : 0 < n := by linarith
  have h₁ : 0 < log (n + 2) := log_pos (by linarith)
  by_cases hp : D ≤ 0
  · exact hp.trans (by positivity)
  have hD := not_le.mp hp
  let q := log (n + 2)
  have hq : 0 < q := h₁
  let a := D / (128 * n * q)
  have ha : 0 < a := by dsimp [a]; positivity
  have h₂ : 2 * D / a = 256 * n * q := by dsimp [a]; field_simp; ring
  have h₃ : 4 * n * a * log (1 + 2 * D / a) ≤ D / 4 := by
    rw [h₂]
    apply (mul_le_mul_of_nonneg_left (log_budget hn) (by positivity : 0 ≤ 4 * n * a)).trans
    change 4 * n * a * (8 * q) ≤ _
    dsimp [a]
    exact le_of_eq (by field_simp; ring)
  have h₄ : A / (4 * a) = 32 * A * n * q / D := by dsimp [a]; field_simp; ring
  have h₅ := hd a ha
  rw [h₄] at h₅
  have h₆ : D ≤ 64 * A * n * q * τ / D + 2 * B * τ := by
    rw [add_mul] at h₅
    rw [div_mul_eq_mul_div] at h₅
    rw [show 64 * A * n * q * τ / D = 2 * (32 * A * n * q * τ / D) by ring]
    linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ hD] at h₆
  have hs := Real.sq_sqrt (show 0 ≤ A * n * q * τ by positivity)
  have hh := Real.sqrt_nonneg (A * n * q * τ)
  change D ≤ 2 * B * τ + 8 * √(A * n * q * τ)
  by_contra! h
  have aux : 0 ≤ 2 * B * τ := by positivity
  have h₇ := mul_lt_mul_of_pos_right (show 8 * √(A * n * q * τ) < D - 2 * B * τ by linarith) hD
  have h₈ := mul_le_mul_of_nonneg_left (show 8 * √(A * n * q * τ) ≤ D by linarith) hh
  nlinarith only [h₇, h₈, hs, h₆]

end MMSE.Motion
