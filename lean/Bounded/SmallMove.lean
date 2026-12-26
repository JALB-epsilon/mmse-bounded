import Bounded.Exit
import Bounded.OppositeScale

/-! Displacements that are small compared with the scale. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

/-- The imaginary part of a zero of a sum of two factors moves little. -/
theorem exists_small_im {k₀ k₁ η : ℝ} (hk₀ : 0 < k₀) (hη : 0 < η) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (I : Set ℂ) (c : ℂ) (k r t₀ t₁ M : ℝ) (Z : ℝ → ℂ),
      k₀ ≤ k → k ≤ k₁ → 1 ≤ M → C * (M * log (2 + r)) ≤ r → 1 ≤ r → t₀ ≤ t₁ →
      k * (t₁ - t₀) ≤ r / 2 → IsOpen I → (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat g₁ k 0 I (ball c (32 * r)) → Heat g₂ (-k) 0 I (ball c (32 * r)) →
      (∀ t ∈ Icc t₀ t₁, ∃ B₁ B₂, Sized (g₁ t) c r B₁ M ∧ Sized (g₂ t) c r B₂ M) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c (r / 2)) →
      (∀ t ∈ Icc t₀ t₁,
        Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) →
      |(Z t₀ - Z t₁).im| ≤ η * r := by
  obtain ⟨A, hA, hgen⟩ := exists_opposite hk₀
  set ν := min (1 / A) (min (η / 2) (η * k₀ / A)) with hν
  have hν0 : 0 < ν := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨C, hC, hnum⟩ := small_numeric (K := 24) (by norm_num) hA hν0
  obtain ⟨W, hW, hwr⟩ : ∃ W : ℝ, 1 ≤ W ∧ W = 1000 + 1000 / k₀ + 2 * max k₁ 1 := by
    refine ⟨_, ?_, rfl⟩
    have h1 : 0 < 1000 / k₀ := by positivity
    linarith [le_max_right k₁ 1]
  refine ⟨C + W, by linarith, fun g₁ g₂ I c k r t₀ t₁ M Z hk hk' hM hs hr hab hτ hI hsub hg₁ hg₂
    hsz hZ hZc hZ0 ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := hk₀.trans_le hk
  have hΛ := one_le_log_two_add hr
  have hMΛ : M ≤ M * log (2 + r) := le_mul_of_one_le_right hM0.le hΛ
  have hMΛ0 : 0 ≤ M * log (2 + r) := hM0.le.trans hMΛ
  rw [add_mul] at hs
  have hWs : W * M ≤ r := by
    have h1 := mul_le_mul_of_nonneg_left hMΛ (by linarith : 0 ≤ W)
    have h2 := mul_nonneg hC.le hMΛ0
    linarith
  have hCs : C * (M * log (2 + r)) ≤ r := by
    have h2 := mul_nonneg (by linarith : 0 ≤ W) hMΛ0
    linarith
  have hNle : (⌊10 * M⌋₊ : ℝ) ≤ 10 * M := Nat.floor_le (by positivity)
  obtain ⟨α, hα, h1, h2⟩ := hnum r M (24 * M / r) ⌊10 * M⌋₊ hr hM hCs (by linarith)
    (by positivity) le_rfl
  have hτ0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hab
  have hmv {t : ℝ} (ht : t ∈ Icc t₀ t₁) : k * |t - t₀| ≤ r / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk0.le).trans hτ
  have hrep {g : ℂ → ℂ → ℂ} {σ : ℂ} {B t : ℝ} (hσ : ‖σ‖ = k) (ht : t ∈ Icc t₀ t₁)
      (h : Sized (g t) c r B M) :
      Represented (shift g σ t₀ t) c (3 * r) ⌊10 * M⌋₊ (24 * M / r) := by
    refine (h.represented hr0 hM0).translate ?_
    rw [norm_mul, hσ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [hmv ht]
  have hkn : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have h5 : ball c (5 * r) ⊆ ball c (32 * r) := ball_subset_ball (by linarith)
  have hmain := hgen g₁ g₂ I c k r t₀ t₁ (24 * M / r) α ⌊10 * M⌋₊ Z hk hr hα (by positivity) hab hτ
    ?_ hI hsub (hg₁.mono subset_rfl h5) (hg₂.mono subset_rfl h5) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) hZ hZc hZ0
  · refine hmain.trans ?_
    rw [mul_add]
    have e1 : A * ((1 / α + 24 * M / r + ⌊10 * M⌋₊ / r) * (t₁ - t₀)) ≤ η / 2 * r := by
      have f1 : ν ≤ η * k₀ / A := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hA] at f1
      have f2 : k₀ * (t₁ - t₀) ≤ r / 2 := (mul_le_mul_of_nonneg_right hk hτ0).trans hτ
      calc _ ≤ A * (ν * (t₁ - t₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hτ0) hA.le
        _ = ν * A * (t₁ - t₀) := by ring
        _ ≤ η * k₀ * (t₁ - t₀) := mul_le_mul_of_nonneg_right f1 hτ0
        _ = η * (k₀ * (t₁ - t₀)) := by ring
        _ ≤ η * (r / 2) := mul_le_mul_of_nonneg_left f2 hη.le
        _ = _ := by ring
    have e2 : ν * r ≤ η / 2 * r :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hr0.le
    linarith
  · have f1 : ν ≤ 1 / A := min_le_left _ _
    rw [le_div_iff₀ hA] at f1
    have := mul_le_mul_of_nonneg_left h1 hA.le
    linarith
  · obtain ⟨B₁, B₂, s1, s2⟩ := hsz t ht
    exact hrep hkn ht s1
  · obtain ⟨B₁, B₂, s1, s2⟩ := hsz t ht
    exact hrep (by rw [norm_neg, hkn]) ht s2
  · obtain ⟨B₁, B₂, s1, s2⟩ := hsz t ht
    have hsl := sized_slice hk₀ hk (hk'.trans (le_max_left k₁ 1)) hM (by rw [← hwr]; exact hWs)
      s1 s2
    obtain ⟨z, hz, h0⟩ := hsl.wronskian_ne hr0 (hg₁.joint.space t (hsub t ht))
      (hg₂.joint.space t (hsub t ht))
    exact ⟨z, ball_subset_ball (by linarith) hz, h0⟩

/-- A zero of one solution moves with the drift, up to a small error. -/
theorem exists_small_single {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g : ℂ → ℂ → ℂ) (a a₀ : ℂ) (I : Set ℂ) (c : ℂ) (r t₀ t₁ M : ℝ) (Z : ℝ → ℂ),
      1 ≤ M → C * (M * log (2 + r)) ≤ r → 1 ≤ r → t₀ ≤ t₁ → t₁ - t₀ ≤ r →
      ‖a‖ * (t₁ - t₀) ≤ r → IsOpen I → (∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) →
      Heat g a a₀ I (ball c (6 * r)) →
      (∀ t ∈ Icc t₀ t₁, Represented (g t) c (6 * r) ⌊10 * M⌋₊ (24 * M / r)) →
      ContinuousOn Z (Icc t₀ t₁) →
      (∀ t ∈ Icc t₀ t₁, Z t + a * (t - t₀) ∈ closedBall c r) →
      (∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) →
      ‖Z t₀ - (Z t₁ + a * (t₁ - t₀))‖ ≤ η * r := by
  obtain ⟨A, hA, hgen⟩ := exists_displacement
  set ν := min (η / 2) (η / (2 * A)) with hν
  have hν0 : 0 < ν := lt_min (by positivity) (by positivity)
  obtain ⟨C, hC, hnum⟩ := small_numeric (K := 24) (by norm_num) hA hν0
  refine ⟨C + 1, by linarith, fun g a a₀ I c r t₀ t₁ M Z hM hs hr hab hτ haτ hI hsub hg hrep hZ hZc
    hZ0 ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < r := by linarith
  have hΛ := one_le_log_two_add hr
  have hMΛ0 : 0 ≤ M * log (2 + r) := by positivity
  have hCs : C * (M * log (2 + r)) ≤ r := by rw [add_mul] at hs; linarith
  have hNle : (⌊10 * M⌋₊ : ℝ) ≤ 10 * M := Nat.floor_le (by positivity)
  obtain ⟨α, hα, h1, h2⟩ := hnum r M (24 * M / r) ⌊10 * M⌋₊ hr hM hCs (by linarith)
    (by positivity) le_rfl
  have hτ0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hab
  let I' := I ∩ {t : ℂ | ‖a‖ * ‖t - t₀‖ < 3 * r}
  have hI' : IsOpen I' := hI.inter (isOpen_lt (by fun_prop) continuous_const)
  have hmv {t : ℝ} (ht : t ∈ Icc t₀ t₁) : ‖a‖ * ‖(t : ℂ) - t₀‖ ≤ r := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (norm_nonneg a)).trans haτ
  have hu : Heat (shift g a t₀) 0 a₀ I' (ball c (3 * r)) :=
    (hg.mono inter_subset_left subset_rfl).shift hI' isOpen_ball fun t ht z hz ↦ by
      rw [mem_ball_iff_norm] at hz ⊢
      have h3 : ‖a‖ * ‖t - t₀‖ < 3 * r := ht.2
      calc _ = ‖(z - c) - a * (t - t₀)‖ := by congr 1; ring
        _ ≤ ‖z - c‖ + ‖a‖ * ‖t - t₀‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ < _ := by linarith
  have hmain := hgen (shift g a t₀) 0 a₀ I' c r t₀ t₁ (24 * M / r) α ⌊10 * M⌋₊
    (fun t ↦ Z t + a * (t - t₀)) hr0 hα (by positivity) hab hI'
    (fun t ht ↦ ⟨hsub t ht, lt_of_le_of_lt (hmv ht) (by linarith)⟩) hu
    (fun t ht ↦ (hrep t ht).translate (by rw [norm_mul]; linarith [hmv ht]))
    (hZ.add (by fun_prop)) hZc (fun t ht ↦ by
      simp only [shift, add_sub_cancel_right]; exact hZ0 t ht)
  dsimp only at hmain
  rw [sub_self, mul_zero, add_zero, norm_zero, add_zero] at hmain
  refine hmain.trans ?_
  rw [mul_add]
  have e1 : A * ((1 / α + 24 * M / r + ⌊10 * M⌋₊ / r) * (t₁ - t₀)) ≤ η / 2 * r := by
    have f1 : ν ≤ η / (2 * A) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at f1
    calc _ ≤ A * (ν * r) := mul_le_mul_of_nonneg_left (mul_le_mul h1 hτ hτ0 hν0.le) hA.le
      _ = ν * (2 * A) / 2 * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr0.le
  have e2 : ν * r ≤ η / 2 * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le
  linarith

end MMSE.Bounded
