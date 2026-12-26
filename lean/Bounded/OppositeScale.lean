import Bounded.Opposite
import Bounded.Cutoff

/-! The orthogonal displacement with a constant that works at every scale. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

theorem opposite_coef {k₀ K k r α b B : ℝ} {N : ℕ} (hk₀ : 0 < k₀) (hK : 0 < K) (hk : k₀ ≤ k)
    (hr : 1 ≤ r) (hα : 0 < α) (hb : 0 ≤ b) (hBe : B ≤ 2 * (1 / α + b + N / r)) (hB0 : 0 ≤ B)
    (hKα : K / α ≤ K * (1 / α + b + N / r)) (hsmall : B + K / α ≤ k / 4) :
    K ^ 2 / (4 * α) + (K * B + N * (K / r / 2)) +
      (B + K / α + (B / r + (K / α) ^ 2) / k) ≤
        (K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀) * (1 / α + b + N / r) := by
  have hk' : 0 < k := hk₀.trans_le hk
  have hr' : 0 < r := one_pos.trans_le hr
  have p1 : 0 < 1 / α := by positivity
  have p2 : (0 : ℝ) ≤ N / r := by positivity
  have p3 : 1 / α ≤ 1 / α + b + N / r := by linarith
  have p4 : N / r ≤ 1 / α + b + N / r := by linarith
  generalize 1 / α + b + N / r = e at *
  have he0 : 0 < e := p1.trans_le p3
  have e1 : K ^ 2 / (4 * α) ≤ K ^ 2 * e := by
    have h1 : K ^ 2 / (4 * α) = K ^ 2 * (1 / α) / 4 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left p3 (sq_nonneg K)
    have h3 := mul_nonneg (sq_nonneg K) p1.le
    linarith
  have e2 : K * B ≤ 2 * K * e := by
    have := mul_le_mul_of_nonneg_left hBe hK.le
    linarith
  have e3 : N * (K / r / 2) ≤ K * e := by
    have h1 : N * (K / r / 2) = K * (N / r) / 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left p4 hK.le
    have h3 := mul_nonneg hK.le p2
    linarith
  have e4 : B / r / k ≤ 2 / k₀ * e := by
    calc _ ≤ B / k₀ := by
          rw [div_div]
          exact div_le_div_of_nonneg_left hB0 hk₀ (by nlinarith)
      _ ≤ 2 * e / k₀ := div_le_div_of_nonneg_right hBe hk₀.le
      _ = _ := by ring
  have e5 : (K / α) ^ 2 / k ≤ K * e := by
    have h0 : 0 ≤ K / α := by positivity
    have h1 : (K / α) ^ 2 / k ≤ K / α := by
      rw [div_le_iff₀ hk', sq]
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    exact h1.trans hKα
  have e6 : 0 ≤ 4 * (2 + K) / k₀ * e := by positivity
  rw [add_div]
  simp only [add_mul]
  linarith

theorem opposite_log {k₀ K r α : ℝ} {N : ℕ} (hk₀ : 0 < k₀) (hK : 0 < K) (hr : 0 < r)
    (hα : 0 < α) : 8 * N * α * log (1 + 4 * (r * K) / α) ≤
      (K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀) *
        (N * α * log (1 + (K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀) * r / α)) := by
  have h1 : 0 ≤ 2 / k₀ := by positivity
  have h1' : 0 ≤ 4 * (2 + K) / k₀ := by positivity
  have h2 : 4 * K ≤ K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀ := by
    linarith [sq_nonneg K]
  have h3 : 8 ≤ K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀ := by linarith [sq_nonneg K]
  generalize K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀ = C at *
  have hC0 : 0 < C := by linarith
  have h4 : log (1 + 4 * (r * K) / α) ≤ log (1 + C * r / α) := by
    refine log_le_log (by positivity) (add_le_add le_rfl ?_)
    refine div_le_div_of_nonneg_right ?_ hα.le
    have := mul_le_mul_of_nonneg_right h2 hr.le
    linarith
  have h5 : 0 ≤ log (1 + C * r / α) := log_nonneg (by
    have : 0 ≤ C * r / α := by positivity
    linarith)
  calc _ ≤ 8 * N * α * log (1 + C * r / α) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 8 * (N * α * log (1 + C * r / α)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem exists_opposite {k₀ : ℝ} (hk₀ : 0 < k₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (I : Set ℂ) (c : ℂ) (k r t₀ t₁ b α : ℝ) (N : ℕ) (Z : ℝ → ℂ),
      k₀ ≤ k → 1 ≤ r → 0 < α → 0 ≤ b → t₀ ≤ t₁ → k * (t₁ - t₀) ≤ r / 2 →
      C * (1 / α + b + N / r) ≤ 1 → IsOpen I → (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat g₁ k 0 I (ball c (5 * r)) → Heat g₂ (-k) 0 I (ball c (5 * r)) →
      (∀ t ∈ Icc t₀ t₁, Represented (shift g₁ k t₀ t) c (3 * r) N b) →
      (∀ t ∈ Icc t₀ t₁, Represented (shift g₂ (-k) t₀ t) c (3 * r) N b) →
      (∀ t ∈ Icc t₀ t₁, ∃ z ∈ ball c (5 * r),
        Complex.exp (k * z) * g₁ t z + Complex.exp (-k * z) * g₂ t z ≠ 0) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c (r / 2)) →
      (∀ t ∈ Icc t₀ t₁,
        Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) →
      |(Z t₀ - Z t₁).im| ≤ C * ((1 / α + b + N / r) * (t₁ - t₀) +
        N * α * log (1 + C * r / α)) := by
  obtain ⟨K, hK, hcoord⟩ := exists_coordinate Complex.imCLM
  set C := K ^ 2 + 5 * K + 10 + 2 / k₀ + 4 * (2 + K) / k₀ with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun g₁ g₂ I c k r t₀ t₁ b α N Z hk hr hα hb hab hτ hs hI hsub hg₁ hg₂ hr₁ hr₂
    hf hZ hZc hZ0 ↦ ?_⟩
  have hk' : 0 < k := hk₀.trans_le hk
  have hr' : 0 < r := one_pos.trans_le hr
  obtain ⟨φ, L, hφ, hℓ⟩ := hcoord c r hr'
  set e := 1 / α + b + N / r with he
  have p1 : 0 < 1 / α := by positivity
  have p2 : (0 : ℝ) ≤ N / r := by positivity
  have he0 : 0 < e := by positivity
  set B := b + 2 * N / (3 * r - 2 * r) with hB
  have hBe : B ≤ 2 * e := by
    rw [hB, show 3 * r - 2 * r = r by ring, mul_div_assoc]
    linarith
  have hB0 : 0 ≤ B := by
    rw [hB, show 3 * r - 2 * r = r by ring]
    positivity
  have hKα : K / α ≤ K * e := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  have hsmall : B + K / α ≤ k / 4 := by
    have h1 : 4 * (2 + K) / k₀ * e ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ he0.le) hs
      have : 0 ≤ 2 / k₀ := by positivity
      rw [hC]; nlinarith [sq_nonneg K]
    rw [div_mul_eq_mul_div, div_le_one hk₀] at h1
    linarith
  have hcoef := opposite_coef hk₀ hK hk hr hα hb hBe hB0 hKα hsmall
  have hlog := opposite_log (N := N) hk₀ hK hr' hα
  rw [← hC] at hcoef hlog
  have key {ψ : ℂ → ℝ} {Λ : ℂ → ℂ →L[ℝ] ℝ} {ℓ : ℂ →L[ℝ] ℝ}
      (hψ : Coordinate ψ Λ c (2 * r) K (K / r) (r * K))
      (h1 : ∀ z ∈ closedBall c r, ψ z = ℓ (z - c)) (h2 : ∀ x : ℝ, ℓ x = 0)
      (h3 : ∀ w, |ℓ w| ≤ ‖w‖) :
      ℓ (Z t₀ - Z t₁) ≤ C * (e * (t₁ - t₀) + N * α * log (1 + C * r / α)) := by
    refine (opposite_coordinate hk' hr' hI hab hτ hsub hg₁ hg₂ hb hr₁ hr₂ hψ (by positivity) h1 h2
      h3 hα hB hsmall hf hZ hZc hZ0).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hab)) hlog).trans_eq
      (by ring)
  have h1 := key hφ hℓ (fun x ↦ Complex.ofReal_im x) Complex.abs_im_le_norm
  have h2 := key (ℓ := -Complex.imCLM) hφ.neg (fun z hz ↦ by
      rw [Pi.neg_apply, hℓ z hz]; rfl) (fun x ↦ by simp) (fun w ↦ by
      simpa using Complex.abs_im_le_norm w)
  rw [abs_le]
  constructor
  · have h3 : (-Complex.imCLM) (Z t₀ - Z t₁) = -(Z t₀ - Z t₁).im := rfl
    rw [h3] at h2
    linarith
  · exact h1

end MMSE.Bounded
