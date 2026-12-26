import Bounded.BoxSum

/-! The interval estimate for two factors with their projected zeros. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

variable {N : ℕ} {k₀ k T R₁ B K J Φ α β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
  {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ : ℝ}

/-- The bisection for the two factors, starting from a bound at the largest scale. -/
theorem Scene.exists_leaves (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁)
    {η D : ℝ} {Z : ℝ → ℂ} {Q : ℝ × ℝ → Prop} (hη : 0 ≤ η) (hD : 1 ≤ D)
    (hstep : ∀ i : ℝ × ℝ, 1 ≤ i.2 → i.2 ≤ D → T - D ≤ i.1 - i.2 → i.1 ≤ T → Q i →
      (∀ t ∈ Icc (i.1 - 3 * i.2) i.1, ∃ z ∈ ball (Z i.1) i.2, pair k g₁ g₂ t z ≠ 0) →
      Held Z η i →
      (∀ t ∈ Icc (i.1 - 2 * i.2) i.1, |(Z t).re - (Z i.1).re| ≤ η / 2 * i.2) ∧
        ∀ t ∈ Icc (i.1 - 3 * i.2) i.1, |(Z t).im - (Z i.1).im| ≤ η * i.2)
    (hne : ∀ t ∈ Icc (T - 3 * D) T, ∃ z, pair k g₁ g₂ t z ≠ 0)
    (hZ : ContinuousOn Z (Icc (T - 3 * D) T)) (hZη : ∀ t ∈ Icc (T - 3 * D) T, ‖Z t‖ ≤ η * D) :
    ∃ S x, Leaves Z η Q T D S x := by
  have hD0 : 0 < D := by linarith
  have hZT := hZη T ⟨by linarith, le_rfl⟩
  have hηD : 0 ≤ η * D := by positivity
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hD one_lt_two
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hmD : 2 ^ m * (D / 2 ^ m) = D := by field_simp
  have hheld : Held Z η (T, 2 ^ m * (D / 2 ^ m)) := by
    rw [hmD]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((norm_sub_le _ _).trans (by dsimp only at ht ⊢; linarith [hZη t ht]))
    · rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans
        ((norm_sub_le _ _).trans (by dsimp only at ht ⊢; linarith [hZη t ht]))
  have hmain := MMSE.Bounded.exists_leaves (Q := Q) hη hZ (fun i h1 h2 h3 h4 hq hh ↦ by
    refine hstep i h1 h2 h3 h4 hq (fun t ht ↦ ?_) hh
    refine exists_ne_in_ball ?_ (hne t ⟨by linarith [ht.1], by linarith [ht.2]⟩) _ (by linarith)
    exact fun z ↦ ((heat_pair h.heat₁ h.heat₂).joint.space t (mem_univ _)).differentiableAt
      Filter.univ_mem) m (D / 2 ^ m) T (by rwa [one_le_div h2m])
    (by rw [div_lt_iff₀ h2m]; rw [pow_succ] at hm2; linarith) hmD.le (by rw [hmD]) le_rfl hheld
  rwa [hmD] at hmain

set_option maxHeartbeats 1000000 in
/-- The interval estimate for the two factors with their projected zeros. -/
theorem exists_box_scene {k₀ k₁ η α K κ : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hηk : 32 * η ≤ k₀) (hα : 1 ≤ α) (hK : 0 < K) (hκ : 0 < κ) :
    ∃ H C c : ℝ, 4 ≤ H ∧ 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ} {k T R₁ B J Φ β X R D : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
      {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} (Z : ℝ → ℂ),
      Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ (T - H * D) (T + H * D) → k ≤ k₁ →
      1 ≤ D → B ≤ c → H * D ≤ R₁ → H * D ≤ X → 0 ≤ lagSize N α X R Φ →
      (∀ t ∈ Icc (T - 3 * D) T, ∃ z, pair k g₁ g₂ t z ≠ 0) →
      ContinuousOn Z (Icc (T - 3 * D) T) →
      (∀ t ∈ Icc (T - 3 * D) T, pair k g₁ g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * D) T, ‖Z t‖ ≤ η * D) →
      ∀ s ∈ Icc (T - D) T, ‖Z s - Z T‖ ≤ C * (B * D + lagSize N α X R Φ) := by
  have hk₁0 : 0 < k₁ := by linarith
  obtain ⟨ℛ, hℛ1, hℛk⟩ : ∃ ℛ : ℝ, 1 ≤ ℛ ∧ 6 * k₁ ≤ ℛ :=
    ⟨1 + 6 * k₁, by linarith, by linarith⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * ℛ + α := ⟨_, rfl⟩
  have hA8 : 8 + α ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨B₁, hB₁1, hB₁A⟩ : ∃ B₁ : ℝ, 1 ≤ B₁ ∧ 16 * A ≤ k₀ * B₁ := by
    refine ⟨1 + 16 * A / k₀, ?_, ?_⟩
    · have : 0 < 16 * A / k₀ := by positivity
      linarith
    · have : k₀ * (1 + 16 * A / k₀) = k₀ + 16 * A := by field_simp
      linarith
  obtain ⟨ε, hε, hstep⟩ := exists_quiet_step (η := η) (ℛ := ℛ) (α := α) (K := K) hk₀ hk₁ hη hη1
    (by linarith) hℛ1 hℛk hα hK
  obtain ⟨ε₀, hε₀0, hε₀ε, hε₀1, hε₀K⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε ∧ ε₀ ≤ 1 / 2 ∧
      ε₀ * (12 * K) ≤ k₀ := by
    refine ⟨min ε (min (1 / 2) (k₀ / (12 * K))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (1 + (1 + 2 * K / α) / k₀) * (1 + 2 * K / (α * κ)) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 10 * (B₁ + 3) / ε₀ := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  -- the length of the time interval and the space available
  obtain ⟨H, h1, h2, h3, h4⟩ : ∃ H : ℝ, 4 ≤ H ∧ B₁ + 4 ≤ H ∧ 1 + 4 * k₁ + 4 * ℛ ≤ H ∧
      1 + (B₁ + 4) + k₁ * B₁ + k₁ * (B₁ + 4) ≤ H := by
    have : 0 < k₁ * B₁ := by positivity
    refine ⟨(1 + 4 * k₁ + 4 * ℛ) + (1 + (B₁ + 4) + k₁ * B₁ + k₁ * (B₁ + 4)), ?_, ?_, ?_, ?_⟩ <;>
      nlinarith
  refine ⟨H, C₁ * 4 + C₂ * 4, min ε (k₀ / 8), h1, by positivity, by positivity, ?_⟩
  intro N k T R₁ B J Φ β X R D φ L g₁ g₂ y₁ y₂ Z h hk hD hB hR hX hl hne hZ hZ0 hZη s hs
  have hD0 : 0 < D := by linarith
  have hB0 := h.B_nonneg
  have hBε : B ≤ ε := hB.trans (min_le_left _ _)
  have hBk : B ≤ k₀ / 8 := hB.trans (min_le_right _ _)
  have g2 : (B₁ + 4) * D ≤ H * D := mul_le_mul_of_nonneg_right h2 hD0.le
  have g3 : (1 + 4 * k₁ + 4 * ℛ) * D ≤ R₁ := (mul_le_mul_of_nonneg_right h3 hD0.le).trans hR
  have g4 : (1 + (B₁ + 4) + k₁ * B₁ + k₁ * (B₁ + 4)) * D ≤ X :=
    (mul_le_mul_of_nonneg_right h4 hD0.le).trans hX
  have g5 : 0 < k₁ * D := by positivity
  have g6 : 0 < k₁ * (B₁ * D) := by positivity
  have hηD : η * D ≤ D := by nlinarith
  have hZT := hZη T ⟨by linarith, le_rfl⟩
  have hkt {t q : ℝ} (hq : |t - T| ≤ q) : k * |t - T| ≤ k₁ * q :=
    mul_le_mul hk hq (abs_nonneg _) hk₁0.le
  have h3D {t : ℝ} (ht : t ∈ Icc (T - 3 * D) T) : |t - T| ≤ 3 * D := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨S, x, hS⟩ := h.exists_leaves (Q := Quiet α A ε₀ k T y₁ y₂ Z) hη.le hD
    (fun i a1 a2 a3 a4 hq hne' hh ↦ by
      have hsub : Icc (i.1 - 3 * i.2) i.1 ⊆ Icc (T - 3 * D) T :=
        Icc_subset_Icc (by linarith) a4
      have h4D : 4 * D ≤ H * D := mul_le_mul_of_nonneg_right h1 hD0.le
      rw [hA] at hq
      refine hstep ε₀ hε₀0.le hε₀ε h hk hBε Z i a1 (by linarith) (by linarith) hq
        (fun t ht ↦ ?_) hne' (hZ.mono hsub) (fun t ht ↦ hZ0 t (hsub ht)) hh.1
      have b1 := hZη i.1 (hsub ⟨by linarith, le_rfl⟩)
      have b2 := hkt (h3D (hsub ht))
      have b3 : 4 * ℛ * i.2 ≤ 4 * ℛ * D := mul_le_mul_of_nonneg_left a2 (by positivity)
      linarith) hne hZ hZη
  have hxb {t : ℝ} (ht : |t - T| ≤ (B₁ + 4) * D) : |x t| ≤ D + (B₁ + 4) * D := by
    have a1 := hS.slow.dist_le t T
    rw [hS.right] at a1
    have a2 := (Complex.abs_re_le_norm (Z T)).trans hZT
    have a3 : 2 * η * |t - T| ≤ 1 * ((B₁ + 4) * D) :=
      mul_le_mul (by linarith) ht (abs_nonneg _) zero_le_one
    calc |x t| = |(x t - (Z T).re) + (Z T).re| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have key := h.sum_leaves hA8 hη.le hη1 hηk hε₀0 hε₀1 hε₀K hBk hB₁1 hB₁A hD hS (by linarith)
    (by linarith) (fun t ht ↦ by linarith [hxb ht, hkt ht]) (fun t ht i hi ↦ by
      obtain ⟨a1, a2, a3, a4⟩ := hS.size i hi
      have b1 := (Complex.re_le_norm (Z i.1)).trans (hZη i.1 ⟨by linarith, a4⟩)
      have b2 : k₀ / 2 * (B₁ * i.2) ≤ k₁ * (B₁ * D) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left a2 (by linarith)) (by positivity)
          hk₁0.le
      have b3 : 0 < (B₁ + 4) * D := by positivity
      linarith [hkt ht]) hZ hZ0 (fun t ht ↦ by
      have b3 : 0 < ℛ * D := by positivity
      linarith [hZη t ht, hkt (h3D ht)])
  rw [← hC₁, ← hC₂] at key
  refine (hS.move s hs).trans (key.trans ?_)
  have e1 : 0 ≤ B * D := by positivity
  nlinarith [mul_nonneg hC₁0.le e1, mul_nonneg hC₂0.le e1]

end MMSE.Bounded
