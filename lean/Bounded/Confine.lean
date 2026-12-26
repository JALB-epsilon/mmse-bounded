import Bounded.SmallMove

/-! First and last times on a disc, and motion of a zero without a hypothesis on its position. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

/-- First time at which a continuous function reaches a level. -/
theorem exists_first {φ : ℝ → ℝ} {a b ρ : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (h0 : φ a ≤ ρ) (h1 : ρ ≤ φ b) : ∃ t ∈ Icc a b, φ t = ρ ∧ ∀ s ∈ Icc a t, φ s ≤ ρ := by
  let A := Icc a b ∩ φ ⁻¹' Ici ρ
  have hA : IsClosed A := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : A.Nonempty := ⟨b, right_mem_Icc.mpr hab, h1⟩
  have hb : BddBelow A := ⟨a, fun t ht ↦ ht.1.1⟩
  have hτ : sInf A ∈ A := hA.csInf_mem hne hb
  have hsub : Icc a (sInf A) ⊆ Icc a b := Icc_subset_Icc_right hτ.1.2
  have hlt (s : ℝ) (hs : s ∈ Icc a (sInf A)) (h : s ≠ sInf A) : φ s < ρ := by
    by_contra hc
    exact h (le_antisymm hs.2 (csInf_le hb ⟨hsub hs, not_lt.mp hc⟩))
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc hτ.1.1 (hφ.mono hsub) (⟨h0, hτ.2⟩ : ρ ∈ Icc (φ a) (φ (sInf A)))
  have e : t = sInf A := by
    by_contra h
    exact absurd hqt (hlt t ht h).ne
  rw [e] at hqt
  refine ⟨sInf A, hτ.1, hqt, fun s hs ↦ ?_⟩
  by_cases h : s = sInf A
  · rw [h, hqt]
  · exact (hlt s hs h).le

/-- Last time at which a continuous function leaves a level. -/
theorem exists_last {φ : ℝ → ℝ} {a b ρ : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (h0 : ρ ≤ φ a) (h1 : φ b ≤ ρ) : ∃ t ∈ Icc a b, φ t = ρ ∧ ∀ s ∈ Icc t b, φ s ≤ ρ := by
  have hc : ContinuousOn (fun s ↦ φ (-s)) (Icc (-b) (-a)) :=
    hφ.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨t, ht, h2, h3⟩ := exists_first (φ := fun s ↦ φ (-s)) (by linarith) hc (ρ := ρ)
    (by simpa using h1) (by simpa using h0)
  refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h2, fun s hs ↦ ?_⟩
  have := h3 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa using this

/-- A path that cannot be at distance `ρ` while it has stayed inside never gets there. -/
theorem confined {Z : ℝ → ℂ} {c : ℂ} {a b ρ : ℝ} (hZ : ContinuousOn Z (Icc a b))
    (h0 : ‖Z a - c‖ ≤ ρ)
    (h : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, Z s ∈ closedBall c ρ) → ‖Z t - c‖ ≠ ρ) :
    ∀ t ∈ Icc a b, Z t ∈ closedBall c ρ := by
  intro t ht
  by_contra hc
  rw [mem_closedBall_iff_norm, not_le] at hc
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, h1, h2⟩ := exists_first (φ := fun s ↦ ‖Z s - c‖) ht.1
    (((hZ.mono hsub).sub continuousOn_const).norm) h0 hc.le
  exact h s (hsub hs) (fun s' hs' ↦ mem_closedBall_iff_norm.mpr (h2 s' hs')) h1

/-- A zero of a sum with opposite drifts, followed for a short time compared with the scale. -/
theorem exists_step_pair {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k r t₀ t₁ M : ℝ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ → 1 ≤ M →
      C * (M * log (2 + r)) ≤ r → 1 ≤ r → t₀ ≤ t₁ → t₁ - t₀ ≤ δ * r →
      Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc t₀ t₁, ∃ B₁ B₂, Sized (g₁ t) (Z t₀) r B₁ M ∧ Sized (g₂ t) (Z t₀) r B₂ M) →
      ContinuousOn Z (Icc t₀ t₁) →
      (∀ t ∈ Icc t₀ t₁,
        Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) →
      |(Z t₁).im - (Z t₀).im| ≤ η * r := by
  obtain ⟨A, hA, hexit⟩ := exists_exit hk₀ hk₁
  have hδ : 0 < 1 / (4 * A + 2 * k₁) := by positivity
  refine ⟨1 / (4 * A + 2 * k₁), hδ, by rw [div_le_one (by positivity)]; linarith,
    fun η hη ↦ ?_⟩
  obtain ⟨C, hC, hsmall⟩ := exists_small_im (k₁ := k₁) hk₀ hη
  refine ⟨C + A, by linarith, fun g₁ g₂ k r t₀ t₁ M Z hk hk' hM hs hr hab hτ hg₁ hg₂ hsz hZ hZ0 ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := hk₀.trans_le hk
  have hΛ := one_le_log_two_add hr
  have hMΛ : M ≤ M * log (2 + r) := le_mul_of_one_le_right hM0.le hΛ
  have hMΛ0 : 0 ≤ M * log (2 + r) := hM0.le.trans hMΛ
  rw [add_mul] at hs
  have hAs : A * (M * log (2 + r)) ≤ r := by
    have := mul_nonneg (by linarith : 0 ≤ C) hMΛ0
    linarith
  have hCs : C * (M * log (2 + r)) ≤ r := by
    have := mul_nonneg (by linarith : 0 ≤ A) hMΛ0
    linarith
  have hAM : A * M ≤ r := (mul_le_mul_of_nonneg_left hMΛ (by linarith)).trans hAs
  have hle1 : M * log (2 + r) ≤ r := by nlinarith
  have hτ' : (4 * A + 2 * k₁) * (t₁ - t₀) ≤ r := by
    calc _ ≤ (4 * A + 2 * k₁) * (1 / (4 * A + 2 * k₁) * r) :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = r := by field_simp
  have hτ0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hab
  have hconf := confined (c := Z t₀) (ρ := r / 2) hZ (by rw [sub_self, norm_zero]; positivity)
    fun t ht hin hcon ↦ by
      have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, sub_self, norm_zero] at hcon; linarith
      have h1 := hexit g₁ g₂ univ (Z t₀) k r t₀ t M Z hk hk' hM hAM ht.1 isOpen_univ
        (fun _ _ ↦ trivial) (hg₁.mono subset_rfl (subset_univ _))
        (hg₂.mono subset_rfl (subset_univ _)) (fun s hs ↦ hsz s (hsub hs)) (hZ.mono hsub)
        (fun s hs ↦ closedBall_subset_closedBall (by linarith) (hin s hs))
        (fun s hs ↦ hZ0 s (hsub hs)) (by rw [norm_sub_rev, hcon])
      have h2 : M * log (2 + r) / r ≤ 1 := (div_le_one hr0).mpr hle1
      have h3 : A * (1 + M * log (2 + r) / r) * (t - t₀) ≤ A * 2 * (t₁ - t₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith [ht.2])
          (by linarith) (by linarith)
      have h4 : 0 ≤ k₁ * (t₁ - t₀) := by positivity
      have h5 : 0 < A * (t₁ - t₀) := mul_pos (by linarith) (by linarith [ht.2])
      nlinarith
  have hkτ : k * (t₁ - t₀) ≤ r / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hk' hτ0
    have h2 : 0 ≤ A * (t₁ - t₀) := by positivity
    nlinarith
  have := hsmall g₁ g₂ univ (Z t₀) k r t₀ t₁ M Z hk hk' hM hCs hr hab hkτ isOpen_univ
    (fun _ _ ↦ trivial) (hg₁.mono subset_rfl (subset_univ _))
    (hg₂.mono subset_rfl (subset_univ _)) hsz hZ hconf hZ0
  rwa [Complex.sub_im, abs_sub_comm] at this

/-- A zero of one solution, followed for a time at most the scale. -/
theorem exists_step_single {η : ℝ} (hη : 0 < η) (hη1 : η < 1) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g : ℂ → ℂ → ℂ) (a a₀ : ℂ) (r t₀ t₁ M : ℝ) (Z : ℝ → ℂ), 1 ≤ M →
      C * (M * log (2 + r)) ≤ r → 1 ≤ r → t₀ ≤ t₁ → t₁ - t₀ ≤ r → ‖a‖ * (t₁ - t₀) ≤ r →
      Heat g a a₀ univ univ → (∀ t ∈ Icc t₀ t₁, ∃ B, Sized (g t) (Z t₀) r B M) →
      ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) →
      ‖Z t₁ + a * (t₁ - t₀) - Z t₀‖ ≤ η * r := by
  obtain ⟨C, hC, hsmall⟩ := exists_small_single hη
  refine ⟨C, hC, fun g a a₀ r t₀ t₁ M Z hM hs hr hab hτ haτ hg hsz hZ hZ0 ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hrep (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
      Represented (g t) (Z t₀) (6 * r) ⌊10 * M⌋₊ (24 * M / r) := by
    obtain ⟨B, hB⟩ := hsz t ht
    exact hB.represented hr0 (by linarith)
  have hstep (t : ℝ) (ht : t ∈ Icc t₀ t₁)
      (hin : ∀ s ∈ Icc t₀ t, Z s + a * (s - t₀) ∈ closedBall (Z t₀) r) :
      ‖Z t₀ - (Z t + a * (t - t₀))‖ ≤ η * r := by
    have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
    exact hsmall g a a₀ univ (Z t₀) r t₀ t M Z hM hs hr ht.1 (by linarith [ht.2])
      ((mul_le_mul_of_nonneg_left (by linarith [ht.2]) (norm_nonneg a)).trans haτ) isOpen_univ
      (fun _ _ ↦ trivial) (hg.mono subset_rfl (subset_univ _)) (fun s hs ↦ hrep s (hsub hs))
      (hZ.mono hsub) hin (fun s hs ↦ hZ0 s (hsub hs))
  have hconf := confined (Z := fun t ↦ Z t + a * (t - t₀)) (c := Z t₀) (ρ := r)
    (hZ.add (by fun_prop)) (by simp [hr0.le]) fun t ht hin hcon ↦ by
      have h1 := hstep t ht hin
      rw [norm_sub_rev, hcon] at h1
      nlinarith
  have := hstep t₁ (right_mem_Icc.mpr hab) hconf
  rwa [norm_sub_rev] at this

end MMSE.Bounded
