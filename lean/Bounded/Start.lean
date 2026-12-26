import Bounded.ClimbBound

/-! The first part of a passage: a zero at distance at most half the scale does not reach the
scale in a time comparable to it. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

variable {k₀ k₁ c κ : ℝ}

theorem start_bound {A J E : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hc : 0 < c) (hκ : 0 < κ)
    (hJ : 0 < J) (hE : 0 ≤ E) (hA : 40 * (k₁ + 3) ≤ A) : ∃ C R₀ : ℝ, 1 ≤ C ∧ 64 ≤ R₀ ∧
    ∀ (k R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (t₁ : ℝ), k₀ ≤ k → k ≤ k₁ →
      Half k c κ A J E R N g → Half k c κ A J E R N G → R₀ ≤ R → 1 ≤ N →
      C * (N * log R * log (log R)) ≤ R → 0 ≤ t₁ → t₁ ≤ J * R → ContinuousOn Z (Icc 0 t₁) →
      (∀ s ∈ Icc (0 : ℝ) t₁, both k g G s (Z s) = 0) →
      (∀ s ∈ Icc 0 t₁, |(Z s).re| ≤ 11 / 10 * R ∧ |(Z s).im| ≤ 11 / 10 * R) →
      |(Z 0).re| ≤ 11 / 20 * R → |(Z 0).im| ≤ 11 / 20 * R →
      |(Z t₁).re| ≤ 4 / 5 * R ∧ |(Z t₁).im| ≤ 4 / 5 * R := by
  obtain ⟨C₁, hC₁, hright⟩ := right_bound hk₁ hJ
  obtain ⟨c₀, C₂, R₂, hc₀, hC₂, hR₂, hclimb⟩ := climb hk₀ hk₁ hc hκ hJ.le hE hA
  obtain ⟨C₃, R₃, hC₃, hR₃, hlate⟩ := late_im (η := 1 / 10) hk₀ hk₁ hc hJ hc₀ (by norm_num)
  refine ⟨max C₁ (max C₂ C₃), max R₂ (max R₃ (exp (exp 1))), hC₁.trans (le_max_left _ _),
    hR₂.trans (le_max_left _ _), fun k R N g G Z t₁ hk hk' h h' hR hN hs ht₁ htJ hZ hZ0 hb hr0 hi0 ↦ ?_⟩
  have hR2 : R₂ ≤ R := (le_max_left _ _).trans hR
  have hR3 : R₃ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRe : exp (exp 1) ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR64 : 64 ≤ R := hR₂.trans hR2
  have hR0 : 0 < R := by linarith
  have hk0 : 0 < k := hk₀.trans_le hk
  have hA2 : 2 ≤ A := by linarith
  have hl1 : exp 1 ≤ log R := by rwa [le_log_iff_exp_le hR0]
  have hl0 : 0 < log R := (exp_pos 1).trans_le hl1
  have hll : 1 ≤ log (log R) := by rwa [le_log_iff_exp_le hl0]
  have hp0 : 0 ≤ N * log R := by positivity
  have hp : N * log R ≤ N * log R * log (log R) := le_mul_of_one_le_right hp0 hll
  have hp1 : 0 ≤ N * log R * log (log R) := hp0.trans hp
  have hs1 : C₁ * (N * log R) ≤ R := ((mul_le_mul_of_nonneg_left hp (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1)).trans hs
  have hs2 : C₂ * (N * log R * log (log R)) ≤ R := (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hp1).trans hs
  have hs3 : C₃ * (N * log R) ≤ R := ((mul_le_mul_of_nonneg_left hp (by linarith)).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp1)).trans hs
  constructor
  · rw [abs_le] at hr0
    have h1 := hright k c κ A E R N g G Z t₁ hk0 hk' hc.le hκ.le hA2 h h' hR64 hN hs1 ht₁ htJ hZ hZ0
      hb (by linarith [hr0.2])
    have h2 := hright k c κ A E R N G g (fun s ↦ -conj (Z s)) t₁ hk0 hk' hc.le hκ.le hA2 h' h hR64
      hN hs1 ht₁ htJ (Complex.continuous_conj.comp_continuousOn hZ).neg
      (fun s hs ↦ h.both_swap h' (hZ0 s hs)) (fun s hs ↦ by simpa using hb s hs)
      (by simp only [Complex.neg_re, Complex.conj_re]; linarith [hr0.1])
    simp only [Complex.neg_re, Complex.conj_re] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  -- the imaginary part, first up to the time `c₀ R`
  set t := min t₁ (c₀ * R) with ht
  have ht0 : 0 ≤ t := le_min ht₁ (by positivity)
  have htt : t ≤ t₁ := min_le_left _ _
  have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right htt
  have hi := abs_le.mp hi0
  have h1 := hclimb k R N g G Z t hk hk' h h' hR2 hN hs2 ht0 (min_le_right _ _) (htt.trans htJ)
    (hZ.mono hsub) (fun s hs ↦ hZ0 s (hsub hs)) (fun s hs ↦ hb s (hsub hs)) hi.2
  have h2 := hclimb k R N g G (fun s ↦ conj (Z s)) t hk hk' h h' hR2 hN hs2 ht0 (min_le_right _ _)
    (htt.trans htJ) (Complex.continuous_conj.comp_continuousOn (hZ.mono hsub))
    (fun s hs ↦ by rw [h.both_symm h', hZ0 s (hsub hs), map_zero])
    (fun s hs ↦ by simpa using hb s (hsub hs)) (by simp only [Complex.conj_im]; linarith)
  simp only [Complex.conj_im] at h2
  rcases min_choice t₁ (c₀ * R) with h3 | h3
  · rw [ht, h3] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsub' : Icc t t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht0
    have h4 := abs_le.mp (hlate k κ A E R N g G Z t t₁ hk hk' hκ.le hA2 h h' hR3 hN hs3
      (by rw [ht, h3]) htt htJ (hZ.mono hsub') (fun s hs ↦ hZ0 s (hsub' hs))
      (fun s hs ↦ hb s (hsub' hs)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end MMSE.Bounded
