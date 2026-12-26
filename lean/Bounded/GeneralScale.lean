import Bounded.General

/-! The third displacement estimate with a constant that works at every scale. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

theorem general_coef {K k r α b : ℝ} {N : ℕ} (hk : 0 < k) (hkK : k ≤ K) (hr : 0 < r)
    (hα : 0 < α) (hb : 0 ≤ b) :
    3 * k ^ 2 / (4 * α) + (4 * k * (b + 2 * N / (3 * r - 2 * r)) + 3 * N * (k / r)) +
      k * (b + 2 * N / (3 * r - 2 * r) + k / α) ≤
        (4 * K ^ 2 + 13 * K + 8) * (1 / α + b + N / r) := by
  have p1 : 0 < 1 / α := by positivity
  have p2 : (0 : ℝ) ≤ N / r := by positivity
  have h1 : 3 * k ^ 2 / (4 * α) + (4 * k * (b + 2 * N / (3 * r - 2 * r)) + 3 * N * (k / r)) +
      k * (b + 2 * N / (3 * r - 2 * r) + k / α) =
      (3 / 4 * k ^ 2 + k ^ 2) * (1 / α) + 5 * k * b + 13 * k * (N / r) := by
    rw [show 3 * r - 2 * r = r by ring]
    field_simp
    ring
  rw [h1]
  have h2 : k ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk.le hkK 2
  have e1 := mul_le_mul_of_nonneg_right h2 p1.le
  have e2 := mul_le_mul_of_nonneg_right hkK hb
  have e3 := mul_le_mul_of_nonneg_right hkK p2
  have hK : 0 < K := hk.trans_le hkK
  have f1 := mul_nonneg (sq_nonneg K) hb
  have f2 := mul_nonneg (sq_nonneg K) p2
  have f3 := mul_nonneg hK.le p1.le
  have f4 := mul_nonneg hK.le hb
  have f5 := mul_nonneg (sq_nonneg K) p1.le
  linarith

theorem general_log {K k r α : ℝ} {N : ℕ} (hk : 0 < k) (hkK : k ≤ K) (hr : 0 < r)
    (hα : 0 < α) : 8 * N * α * log (1 + 4 * (r * k) / α) ≤
      (4 * K ^ 2 + 13 * K + 8) * (N * α * log (1 + 2 * (4 * K ^ 2 + 13 * K + 8) * r / α)) := by
  have hK : 0 < K := hk.trans_le hkK
  have h2 : 4 * k ≤ 2 * (4 * K ^ 2 + 13 * K + 8) := by linarith [sq_nonneg K]
  have h3 : 8 ≤ 4 * K ^ 2 + 13 * K + 8 := by linarith [sq_nonneg K]
  generalize 4 * K ^ 2 + 13 * K + 8 = C at *
  have hC0 : 0 < C := by linarith
  have h4 : log (1 + 4 * (r * k) / α) ≤ log (1 + 2 * C * r / α) := by
    refine log_le_log (by positivity) (add_le_add le_rfl ?_)
    refine div_le_div_of_nonneg_right ?_ hα.le
    have := mul_le_mul_of_nonneg_right h2 hr.le
    linarith
  have h5 : 0 ≤ log (1 + 2 * C * r / α) := log_nonneg (by
    have : 0 ≤ 2 * C * r / α := by positivity
    linarith)
  calc _ ≤ 8 * N * α * log (1 + 2 * C * r / α) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 8 * (N * α * log (1 + 2 * C * r / α)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem exists_general : ∃ C : ℝ, 0 < C ∧
    ∀ (A₁ A₂ : ℂ → ℂ → ℂ) (κ : ℂ) (I : Set ℂ) (c : ℂ) (r t₀ t₁ b α : ℝ) (N : ℕ) (Z : ℝ → ℂ),
      0 < r → 0 < α → 0 ≤ b → t₀ ≤ t₁ → IsOpen I → (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat A₁ 0 κ I (ball c (3 * r)) → Heat A₂ 0 κ I (ball c (3 * r)) →
      (∀ t ∈ Icc t₀ t₁, Represented (wronskian A₁ A₂ t) c (3 * r) N b) →
      (∀ t ∈ Icc t₀ t₁, Represented (A₁ t) c (3 * r) N b) →
      (∀ t ∈ Icc t₀ t₁, ∃ z ∈ ball c (3 * r), A₁ t z + A₂ t z ≠ 0) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c r) →
      (∀ t ∈ Icc t₀ t₁, A₁ t (Z t) + A₂ t (Z t) = 0) →
      ‖Z t₀ - Z t₁‖ ≤ C * ((1 / α + b + N / r) * (t₁ - t₀) +
        N * α * log (1 + C * r / α)) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_coordinate Complex.reCLM
  obtain ⟨K₂, hK₂, h₂⟩ := exists_coordinate Complex.imCLM
  set K := max K₁ K₂ with hK
  have hK0 : 0 < K := lt_max_of_lt_left hK₁
  refine ⟨2 * (4 * K ^ 2 + 13 * K + 8), by positivity, fun A₁ A₂ κ I c r t₀ t₁ b α N Z hr hα hb
    hab hI hsub hA hA' hr₁ hr₂ hf hZ hZc hZ0 ↦ ?_⟩
  have key {ℓ : ℂ →L[ℝ] ℝ} {k : ℝ} (hk : 0 < k) (hkK : k ≤ K) {φ : ℂ → ℝ}
      {L : ℂ → ℂ →L[ℝ] ℝ} (hφ : Coordinate φ L c (2 * r) k (k / r) (r * k))
      (hℓ : ∀ z ∈ closedBall c r, φ z = ℓ (z - c)) :
      |ℓ (Z t₀ - Z t₁)| ≤ (4 * K ^ 2 + 13 * K + 8) * ((1 / α + b + N / r) * (t₁ - t₀) +
        N * α * log (1 + 2 * (4 * K ^ 2 + 13 * K + 8) * r / α)) := by
    have hZ2 : ∀ t ∈ Icc t₀ t₁, dist (Z t) c ≤ 2 * r := fun t ht ↦
      (mem_closedBall.mp (hZc t ht)).trans (by linarith)
    have h3 := general_coordinate hA hA' hI hab hsub (by positivity) (by linarith) hb hr₁ hr₂ hφ
      (by positivity) hα rfl hf hZ hZ2 hZ0
    have h4 := general_coordinate hA hA' hI hab hsub (by positivity) (by linarith) hb hr₁ hr₂
      hφ.neg (by positivity) hα rfl hf hZ hZ2 hZ0
    have hl := left_mem_Icc.mpr hab
    have hr' := right_mem_Icc.mpr hab
    simp only [Pi.neg_apply] at h4
    rw [hℓ _ (hZc _ hl), hℓ _ (hZc _ hr')] at h3 h4
    have h5 : ℓ (Z t₀ - Z t₁) = ℓ (Z t₀ - c) - ℓ (Z t₁ - c) := by rw [← map_sub]; congr 1; ring
    have h8 := add_le_add (mul_le_mul_of_nonneg_right (general_coef (N := N) hk hkK hr hα hb)
      (sub_nonneg.mpr hab)) (general_log (N := N) hk hkK hr hα)
    rw [h5, abs_le]
    constructor <;> linarith
  obtain ⟨φ₁, L₁, hφ₁, hℓ₁⟩ := h₁ c r hr
  obtain ⟨φ₂, L₂, hφ₂, hℓ₂⟩ := h₂ c r hr
  have h3 := key hK₁ (le_max_left _ _) hφ₁ hℓ₁
  have h4 := key hK₂ (le_max_right _ _) hφ₂ hℓ₂
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h3 h4).trans_eq (by ring))

end MMSE.Bounded
