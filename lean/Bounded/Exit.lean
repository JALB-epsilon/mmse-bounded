import Bounded.GeneralScale
import Bounded.WronskianSize
import Bounded.ExitTime
import Bounded.Transfer
import Bounded.Displace

/-! A zero needs a time comparable to the scale to move a distance comparable to the scale,
up to a logarithmic loss. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

theorem Sized.wronskian_ne {G₁ G₂ : ℂ → ℂ} {c : ℂ} {k r B M : ℝ} (hr : 0 < r)
    (hG₁ : DifferentiableOn ℂ G₁ (ball c (32 * r))) (hG₂ : DifferentiableOn ℂ G₂ (ball c (32 * r)))
    (h : Sized (slice k G₁ G₂) c (3 / 4 * r) B M) :
    ∃ z ∈ ball c r, Complex.exp (k * z) * G₁ z + Complex.exp (-k * z) * G₂ z ≠ 0 := by
  obtain ⟨w, hw, hlow⟩ := h.lower
  have hwb : w ∈ ball c r := closedBall_subset_ball (by linarith) hw
  have hw32 : ball c (32 * r) ∈ 𝓝 w := isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hwb)
  by_contra hcon
  push_neg at hcon
  have h1 := (hasDerivAt_exp_mul (a := k) (hG₁.differentiableAt hw32)).add
    (hasDerivAt_exp_mul (a := -k) (hG₂.differentiableAt hw32))
  have h2 := h1.unique ((hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_ball.mem_nhds hwb) hcon))
  have h3 := hcon w hwb
  have e : Complex.exp (k * w) * Complex.exp (-k * w) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have h4 : slice k G₁ G₂ w = 0 := by
    simp only [slice]
    linear_combination -(2 * k * G₁ w * G₂ w + deriv G₁ w * G₂ w - G₁ w * deriv G₂ w) * e +
      Complex.exp (-k * w) * G₂ w * h2 -
      Complex.exp (-k * w) * (-k * G₂ w + deriv G₂ w) * h3
  rw [h4, norm_zero] at hlow
  exact absurd hlow (not_le.mpr (exp_pos _))

/-- Exit time for a zero of a sum of two factors with opposite drifts. -/
theorem exists_exit {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (I : Set ℂ) (c : ℂ) (k r t₀ t₁ M : ℝ) (Z : ℝ → ℂ),
      k₀ ≤ k → k ≤ k₁ → 1 ≤ M → C * M ≤ r → t₀ ≤ t₁ → IsOpen I →
      (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat g₁ k 0 I (ball c (32 * r)) → Heat g₂ (-k) 0 I (ball c (32 * r)) →
      (∀ t ∈ Icc t₀ t₁, ∃ B₁ B₂, Sized (g₁ t) c r B₁ M ∧ Sized (g₂ t) c r B₂ M) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c r) →
      (∀ t ∈ Icc t₀ t₁,
        Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) →
      r / 2 ≤ ‖Z t₀ - Z t₁‖ → r ≤ C * (1 + M * log (2 + r) / r) * (t₁ - t₀) := by
  obtain ⟨A, hA, hgen⟩ := exists_general
  set W := 1000 + 1000 / k₀ + 2 * k₁ with hW
  have hW1 : 1000 ≤ W := by
    have : 0 < 1000 / k₀ := by positivity
    linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨C, hC, hnum⟩ := exit_numeric (K := 32 * W) (Q := k₁) (A := A) (by linarith) hk₁.le hA
  refine ⟨C + W, by linarith, fun g₁ g₂ I c k r t₀ t₁ M Z hk hk' hM hs hab hI hsub hg₁ hg₂ hsz
    hZ hZc hZ0 hδ ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hWs : W * M ≤ r := by nlinarith
  have hr : 1 ≤ r := by nlinarith
  have hr0 : 0 < r := by linarith
  have hMr : M ≤ r := by nlinarith
  have hk0 : 0 < k := hk₀.trans_le hk
  have hsub3 : ball c (3 * r) ⊆ ball c (32 * r) := ball_subset_ball (by linarith)
  have hsub4 : ball c (3 * r) ⊆ ball c (6 * (3 / 4 * r)) := ball_subset_ball (by linarith)
  have hkn : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have hh₁ := hg₁.twist isOpen_ball
  have hh₂ := hg₂.twist isOpen_ball
  rw [neg_sq] at hh₂
  set N := ⌊10 * (W * M)⌋₊ with hN
  have hNle : (N : ℝ) ≤ 10 * (W * M) := Nat.floor_le (by positivity)
  set b := k₁ + 32 * W * M / r with hb
  have hslice (t : ℝ) (ht : t ∈ Icc t₀ t₁) : ∃ B, Sized (slice k (g₁ t) (g₂ t)) c (3 / 4 * r) B
      (W * M) := by
    obtain ⟨B₁, B₂, h1, h2⟩ := hsz t ht
    exact ⟨B₁ + B₂, sized_slice hk₀ hk hk' hM hWs h1 h2⟩
  have hstep := hgen (twist k g₁) (twist (-k) g₂) (-((k : ℂ) ^ 2 / 2)) I c r t₀ t₁ b
  refine (hnum r M b (t₁ - t₀) _ N hr hM hMr (sub_nonneg.mpr hab) (by nlinarith) le_rfl
    (fun α hα ↦ hstep α N Z hr0 hα (by positivity) hab hI hsub (hh₁.mono subset_rfl hsub3)
      (hh₂.mono subset_rfl hsub3) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hZ hZc hZ0)
    hδ).trans ?_
  · obtain ⟨B, hB⟩ := hslice t ht
    refine ((hB.represented (by positivity) (by positivity)).mono (by linarith) le_rfl ?_).congr
      fun z hz ↦ ?_
    · have : 24 * (W * M) / (3 / 4 * r) = 32 * W * M / r := by field_simp; ring
      rw [this]; linarith
    · have hn := isOpen_ball.mem_nhds (hsub3 hz)
      exact wronskian_twist ((hg₁.joint.space t (hsub t ht)).differentiableAt hn)
        ((hg₂.joint.space t (hsub t ht)).differentiableAt hn)
  · obtain ⟨B₁, -, h1, -⟩ := hsz t ht
    refine ((h1.represented hr0 hM0).exp_mul k).mono (by linarith)
      (Nat.floor_le_floor (by nlinarith)) ?_
    rw [hkn, hb]
    refine add_le_add hk' (div_le_div_of_nonneg_right (by nlinarith) hr0.le)
  · obtain ⟨B, hB⟩ := hslice t ht
    obtain ⟨z, hz, h0⟩ := hB.wronskian_ne hr0 (hg₁.joint.space t (hsub t ht))
      (hg₂.joint.space t (hsub t ht))
    exact ⟨z, ball_subset_ball (by linarith) hz, h0⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ?_)
      (sub_nonneg.mpr hab)
    have : 0 ≤ log (2 + r) := log_nonneg (by linarith)
    positivity

/-- Exit time for a zero of one solution with bounded drift. -/
theorem exists_exit_single {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g : ℂ → ℂ → ℂ) (a a₀ : ℂ) (I : Set ℂ) (c : ℂ) (r t₀ t₁ M : ℝ) (Z : ℝ → ℂ),
      ‖a‖ ≤ k₁ → 1 ≤ M → C * M ≤ r → t₀ ≤ t₁ → IsOpen I → (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat g a a₀ I (ball c (3 * r)) →
      (∀ t ∈ Icc t₀ t₁, Represented (g t) c (3 * r) ⌊10 * M⌋₊ (24 * M / r)) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c r) →
      (∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) →
      r / 2 ≤ ‖Z t₀ - Z t₁‖ → r ≤ C * (1 + M * log (2 + r) / r) * (t₁ - t₀) := by
  obtain ⟨A, hA, hgen⟩ := exists_displacement
  obtain ⟨C, hC, hnum⟩ := exit_numeric (K := 24) (Q := k₁) (A := A) (by norm_num) hk₁.le hA
  refine ⟨C + 1, by linarith, fun g a a₀ I c r t₀ t₁ M Z ha hM hs hab hI hsub hg hr' hZ hZc hZ0
    hδ ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hMr : M ≤ r := by nlinarith
  have hr : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hNle : (⌊10 * M⌋₊ : ℝ) ≤ 10 * M := Nat.floor_le (by positivity)
  refine (hnum r M (24 * M / r + ‖a‖) (t₁ - t₀) _ ⌊10 * M⌋₊ hr hM hMr (sub_nonneg.mpr hab)
    (by linarith) (by linarith) (fun α hα ↦ ?_) hδ).trans ?_
  · rw [← add_assoc]
    exact hgen g a a₀ I c r t₀ t₁ (24 * M / r) α _ Z hr0 hα (by positivity) hab hI hsub hg hr'
      hZ hZc hZ0
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ?_)
      (sub_nonneg.mpr hab)
    have : 0 ≤ log (2 + r) := log_nonneg (by linarith)
    positivity

end MMSE.Bounded
