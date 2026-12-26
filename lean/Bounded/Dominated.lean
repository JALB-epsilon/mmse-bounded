import Bounded.Circles
import Bounded.Sized

/-! Adding a small function to a function with few zeros. The number of zeros stays
proportional to the original number, also when the factor without zeros varies a lot. -/

noncomputable section
open Set Metric Real

namespace MMSE.Bounded

variable {G E : ℂ → ℂ} {c : ℂ} {r b m : ℝ} {N : ℕ}

theorem exp_seven : (576 : ℝ) ≤ exp 7 := by
  have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h2 : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
  rw [h2]
  calc (576 : ℝ) ≤ 2.7 ^ 7 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 7

theorem Represented.add_small (hG : Represented G c (32 * r) N b) (hr : 0 < r) (hb : 0 ≤ b)
    (hN : 1 ≤ N) (hE : DifferentiableOn ℂ E (ball c (32 * r))) (hm0 : 0 < m)
    (hsmall : ∀ z ∈ ball c (32 * r), ‖E z‖ * exp (7 * N + 64 * r * b + 1) ≤ m)
    (hm : ∃ w ∈ ball c (32 * r), m ≤ ‖G w‖) :
    Represented (fun z ↦ G z + E z) c (6 * r) (80 * N) (192 * N / r + b) := by
  obtain ⟨n, p, h, hn, hh, heq, h0, hl⟩ := hG
  obtain ⟨w₁, hw₁, hm⟩ := hm
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr32 : 32 * r = 2 * (16 * r) := by ring
  obtain ⟨w, hw, hfar⟩ := exists_far_disc (c := c) p (show 0 < 16 * r by positivity) hr
    (by linarith) (w₀ := c) (closedBall_subset_closedBall (by linarith))
  have hwb : w ∈ ball c (32 * r) := closedBall_subset_ball (by linarith) hw
  have hpow : (36 * (16 * r) / r) ^ n ≤ exp (7 * N) := by
    have h1 : 36 * (16 * r) / r = 576 := by field_simp; norm_num
    rw [h1, show exp (7 * (N : ℝ)) = exp 7 ^ N by rw [← exp_nat_mul]; ring_nf]
    exact (pow_le_pow_right₀ (by norm_num) hn).trans (pow_le_pow_left₀ (by norm_num) exp_seven N)
  have hfar' : ∀ z ∈ ball c (32 * r), ∏ i, ‖z - p i‖ ≤ exp (7 * N) * ∏ i, ‖w - p i‖ :=
    fun z hz ↦ (hfar z (by rw [← hr32]; exact ball_subset_closedBall hz)).trans
      (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hdist {z z' : ℂ} (hz : z ∈ ball c (32 * r)) (hz' : z' ∈ ball c (32 * r)) :
      ‖z - z'‖ ≤ 64 * r := by
    calc ‖z - z'‖ = ‖(z - c) - (z' - c)‖ := by congr 1; ring
      _ ≤ 32 * r + 32 * r := (norm_sub_le _ _).trans
        (add_le_add (mem_ball_iff_norm.mp hz).le (mem_ball_iff_norm.mp hz').le)
      _ = _ := by ring
  set P := ∏ i, ‖w - p i‖ with hP
  have hmP {z : ℂ} (hz : z ∈ ball c (32 * r)) :
      m ≤ exp (7 * N + 64 * r * b) * (P * ‖h z‖) := by
    refine hm.trans ?_
    rw [heq w₁ hw₁, norm_mul, norm_prod, exp_add]
    have h1 : ‖h w₁‖ ≤ exp (64 * r * b) * ‖h z‖ :=
      (norm_le_of_logDeriv hh h0 hl hz hw₁).trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (by nlinarith [hdist hw₁ hz])) (norm_nonneg _))
    calc _ ≤ (exp (7 * N) * P) * (exp (64 * r * b) * ‖h z‖) :=
          mul_le_mul (hfar' w₁ hw₁) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hP0 : 0 < P := by
    refine (Finset.prod_nonneg fun i _ ↦ norm_nonneg _).lt_of_ne' fun h1 ↦ ?_
    have := hmP hw₁
    rw [hP, h1, zero_mul, mul_zero] at this
    linarith
  -- the second term, divided by the factor without zeros
  have hsmall' {z : ℂ} (hz : z ∈ ball c (32 * r)) : ‖E z / h z‖ ≤ P / 2 := by
    have h1 : 0 < ‖h z‖ := norm_pos_iff.mpr (h0 z hz)
    rw [norm_div, div_le_iff₀ h1]
    have h2 := (hsmall z hz).trans (hmP hz)
    rw [exp_add _ 1] at h2
    have h3 : ‖E z‖ * exp 1 ≤ P * ‖h z‖ := by
      have h4 : exp (7 * N + 64 * r * b) * (‖E z‖ * exp 1) ≤
          exp (7 * N + 64 * r * b) * (P * ‖h z‖) := by
        calc _ = _ := by ring
          _ ≤ _ := h2
      exact le_of_mul_le_mul_left h4 (exp_pos _)
    nlinarith [exp_one_gt_d9, norm_nonneg (E z)]
  have hQ : Sized (fun z ↦ (∏ i, (z - p i)) + E z / h z) c r (log P) (8 * N) := by
    refine ⟨?_, fun z hz ↦ ?_, w, hw, ?_⟩
    · exact (DifferentiableOn.fun_finset_prod fun i _ ↦ by fun_prop).add (hE.div hh h0)
    · rw [exp_add, exp_log hP0]
      refine (norm_add_le _ _).trans ?_
      rw [norm_prod]
      have h1 : exp (8 * N) = exp (7 * N) * exp N := by rw [← exp_add]; ring_nf
      have h2 : 2 ≤ exp N := by linarith [add_one_le_exp (N : ℝ)]
      have h3 : 1 ≤ exp (7 * N) := one_le_exp (by positivity)
      have h4 := hfar' z hz
      have h5 := hsmall' hz
      rw [h1]
      nlinarith [mul_le_mul h3 h2 (by norm_num) (exp_pos _).le, mul_pos hP0 (exp_pos (7 * N))]
    · rw [exp_sub, exp_log hP0]
      have h1 : P ≤ ‖∏ i, (w - p i)‖ := by rw [norm_prod]
      have h2 := norm_sub_le_norm_add (∏ i, (w - p i)) (E w / h w)
      have h3 := hsmall' hwb
      have h4 : P / exp (8 * N) ≤ P / 2 := by
        refine div_le_div_of_nonneg_left hP0.le two_pos ?_
        linarith [add_one_le_exp (8 * (N : ℝ))]
      linarith
  obtain ⟨n', p', h', hn', hh', heq', h0', hl'⟩ := hQ.represented hr (by positivity)
  have hsub : ball c (6 * r) ⊆ ball c (32 * r) := ball_subset_ball (by linarith)
  refine ⟨n', p', fun z ↦ h' z * h z, hn'.trans ?_, hh'.mul (hh.mono hsub), fun z hz ↦ ?_,
    fun z hz ↦ mul_ne_zero (h0' z hz) (h0 z (hsub hz)), fun z hz ↦ ?_⟩
  · refine Nat.floor_le_of_le ?_
    push_cast; linarith
  · rw [← mul_assoc, ← heq' z hz]
    dsimp only
    rw [heq z (hsub hz), add_mul, div_mul_cancel₀ _ (h0 z (hsub hz))]
  · rw [logDeriv_mul z (h0' z hz) (h0 z (hsub hz))
      (hh'.differentiableAt (isOpen_ball.mem_nhds hz))
      (hh.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))]
    refine (norm_add_le _ _).trans (add_le_add ((hl' z hz).trans (le_of_eq ?_)) (hl z (hsub hz)))
    ring

end MMSE.Bounded
