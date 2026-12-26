import Bounded.HeatCloud
import Bounded.Cutoff

/-! Displacement of a zero of a solution of the heat equation with drift. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ t₀ t₁ M J Φ b α : ℝ} {N : ℕ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {Z : ℝ → ℂ}

theorem Heat.displacement_coordinate (hg : Heat g a a₀ I (ball c ρ₂)) (hI : IsOpen I)
    (hab : t₀ ≤ t₁) (hsub : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) (h0 : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂)
    (hb0 : 0 ≤ b) (hrep : ∀ t ∈ Icc t₀ t₁, Represented (g t) c ρ₂ N b)
    (hφ : Coordinate φ L c ρ₁ M J Φ) (hJ : 0 ≤ J) (hα : 0 < α)
    (hZ : ContinuousOn Z (Icc t₀ t₁)) (hZc : ∀ t ∈ Icc t₀ t₁, dist (Z t) c ≤ ρ₁)
    (hZ0 : ∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) :
    φ (Z t₀) - φ (Z t₁) ≤ (M ^ 2 / (4 * α) + (M * (b + 2 * N / (ρ₂ - ρ₁) + ‖a‖) + N * (J / 2))) *
      (t₁ - t₀) + 4 * N * α * log (1 + 4 * Φ / α) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound c)
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hφ.deriv z).continuousAt
  obtain ⟨x, E, hE, hxc, hxb, -, hloc⟩ := hg.exists_cloud hI hsub h0 hρ hb0 hrep hφ
  have h1 := cloud_projection (p := x) (x := fun t ↦ φ (Z t)) (D := 2 * Φ)
    (C := M ^ 2 * 1 / (4 * α) + (M * (b + 2 * N / (ρ₂ - ρ₁) + ‖a‖) + N * (J * 1 / 2)))
    hα (by positivity) hab hE hxc (hφc.comp_continuousOn hZ)
    (fun t ht i ↦ (abs_sub _ _).trans (by linarith [hφ.bound (Z t), hxb t ht i]))
    fun t ht hn ↦ by
      obtain ⟨q, z, d, F, hq, hqz, hd, hF, hFb, hder, hlist⟩ := hloc t ht hn
      have htI := Ioo_subset_Icc_self ht
      obtain ⟨i, hi⟩ := hlist (Z t) (hZc t htI) (hZ0 t htI)
      refine ⟨q, hq, listed_speed hα ⟨i, by rw [hqz, hi]⟩, _, hder, fun s hs ↦ ?_⟩
      have hf := project_force (p := q t) (z := z) (d := fun i ↦ d i - a) (F := F)
        (L := fun i ↦ L (z i)) (B := b + 2 * N / (ρ₂ - ρ₁) + ‖a‖) (A := 1) (M := M) (J := J)
        (v := fun i ↦ L (z i) (d i + ∑ j, F i j) - L (z i) a) hM hJ
        (fun i ↦ (norm_sub_le _ _).trans (add_le_add (hd i) le_rfl)) hF hFb
        (fun i j ↦ by rw [hqz, hqz]; exact hφ.sub_le _ _) (fun i ↦ hφ.norm_le _)
        (fun i j ↦ hφ.lip _ _) (fun i ↦ by
          dsimp only
          rw [← map_sub]; congr 1; ring)
      rw [Fintype.card_fin] at hf
      exact hf.control hα (by positivity) s hs
  rw [Fintype.card_fin, mul_one, mul_one, show 2 * (2 * Φ) = 4 * Φ by ring] at h1
  exact h1

/-- A constant that works for all discs, times and solutions. -/
theorem exists_displacement : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℂ → ℂ → ℂ) (a a₀ : ℂ) (I : Set ℂ) (c : ℂ) (r t₀ t₁ b α : ℝ) (N : ℕ) (Z : ℝ → ℂ),
      0 < r → 0 < α → 0 ≤ b → t₀ ≤ t₁ → IsOpen I → (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat g a a₀ I (ball c (3 * r)) →
      (∀ t ∈ Icc t₀ t₁, Represented (g t) c (3 * r) N b) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c r) →
      (∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) →
      ‖Z t₀ - Z t₁‖ ≤ C * ((1 / α + b + ‖a‖ + N / r) * (t₁ - t₀) +
        N * α * log (1 + C * r / α)) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_coordinate Complex.reCLM
  obtain ⟨K₂, hK₂, h₂⟩ := exists_coordinate Complex.imCLM
  set K := max K₁ K₂ with hK
  have hK0 : 0 < K := lt_max_of_lt_left hK₁
  refine ⟨8 * (K ^ 2 + K + 1), by positivity,
    fun g a a₀ I c r t₀ t₁ b α N Z hr hα hb hab hI hsub hg hrep hZ hZc hZ0 ↦ ?_⟩
  -- one coordinate, with either sign
  have key {ℓ : ℂ →L[ℝ] ℝ} {k : ℝ} (hk : 0 < k) (hkK : k ≤ K) {φ : ℂ → ℝ}
      {L : ℂ → ℂ →L[ℝ] ℝ} (hφ : Coordinate φ L c (2 * r) k (k / r) (r * k))
      (hℓ : ∀ z ∈ closedBall c r, φ z = ℓ (z - c)) :
      |ℓ (Z t₀ - Z t₁)| ≤ (K ^ 2 + 3 * K) * (1 / α + b + ‖a‖ + N / r) * (t₁ - t₀) +
        4 * N * α * log (1 + 8 * (K ^ 2 + K + 1) * r / α) := by
    have hZ2 : ∀ t ∈ Icc t₀ t₁, dist (Z t) c ≤ 2 * r := fun t ht ↦
      (mem_closedBall.mp (hZc t ht)).trans (by linarith)
    have h3 := hg.displacement_coordinate hI hab hsub (by positivity) (by linarith) hb hrep hφ
      (by positivity) hα hZ hZ2 hZ0
    have h4 := hg.displacement_coordinate hI hab hsub (by positivity) (by linarith) hb hrep
      hφ.neg (by positivity) hα hZ hZ2 hZ0
    have hl := left_mem_Icc.mpr hab
    have hr' := right_mem_Icc.mpr hab
    simp only [Pi.neg_apply] at h4
    rw [hℓ _ (hZc _ hl), hℓ _ (hZc _ hr')] at h3 h4
    have h5 : ℓ (Z t₀ - Z t₁) = ℓ (Z t₀ - c) - ℓ (Z t₁ - c) := by rw [← map_sub]; congr 1; ring
    have h6 : k ^ 2 / (4 * α) + (k * (b + 2 * N / (3 * r - 2 * r) + ‖a‖) + N * (k / r / 2))
        ≤ (K ^ 2 + 3 * K) * (1 / α + b + ‖a‖ + N / r) := by
      have e1 : k ^ 2 / (4 * α) ≤ K ^ 2 * (1 / α) := by
        rw [mul_one_div]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hk.le hkK 2) hα (by linarith)
      have e2 : k * (b + 2 * N / (3 * r - 2 * r) + ‖a‖) ≤ K * (b + 2 * (N / r) + ‖a‖) := by
        rw [show 3 * r - 2 * r = r by ring, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hkK (by positivity)
      have e3 : N * (k / r / 2) ≤ K * (N / r) := by
        rw [show (N : ℝ) * (k / r / 2) = k / 2 * (N / r) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have p1 : 0 ≤ 1 / α := by positivity
      have p2 : (0 : ℝ) ≤ N / r := by positivity
      have p3 := norm_nonneg a
      have p4 : 0 ≤ K ^ 2 := by positivity
      nlinarith [mul_nonneg p4 hb, mul_nonneg p4 p2, mul_nonneg p4 p3, mul_nonneg hK0.le hb,
        mul_nonneg hK0.le p1, mul_nonneg hK0.le p3, mul_nonneg hK0.le p2]
    have h7 : log (1 + 4 * (r * k) / α) ≤ log (1 + 8 * (K ^ 2 + K + 1) * r / α) := by
      refine log_le_log (by positivity) (add_le_add_right ?_ 1)
      refine div_le_div_of_nonneg_right ?_ hα.le
      nlinarith [mul_le_mul_of_nonneg_left hkK hr.le, sq_nonneg K]
    have h8 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hab)
    have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 4 * N * α)
    rw [h5, abs_le]
    constructor <;> linarith
  obtain ⟨φ₁, L₁, hφ₁, hℓ₁⟩ := h₁ c r hr
  obtain ⟨φ₂, L₂, hφ₂, hℓ₂⟩ := h₂ c r hr
  have h3 := key hK₁ (le_max_left _ _) hφ₁ hℓ₁
  have h4 := key hK₂ (le_max_right _ _) hφ₂ hℓ₂
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h3 h4).trans ?_)
  have p1 : 0 ≤ (1 / α + b + ‖a‖ + N / r) * (t₁ - t₀) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hab)
  have p2 : 0 ≤ N * α * log (1 + 8 * (K ^ 2 + K + 1) * r / α) :=
    mul_nonneg (by positivity) (log_nonneg (by
      have : 0 ≤ 8 * (K ^ 2 + K + 1) * r / α := by positivity
      linarith))
  have p3 : 0 ≤ K ^ 2 := by positivity
  nlinarith [mul_nonneg p3 p1, mul_nonneg hK0.le p1, mul_nonneg p3 p2, mul_nonneg hK0.le p2]

end MMSE.Bounded
