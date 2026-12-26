import Bounded.LateMove

/-! Time needed to reach a good height early in a passage. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

variable {k k₁ c κ A J E R N : ℝ} {g G : ℂ → ℂ → ℂ}

theorem exp_neg_one_le : exp (-1 : ℝ) ≤ 1 / 2 := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [exp_one_gt_d9])

/-- At a good height the half is not small at later times near the same height. -/
theorem Half.low_point (h : Half k c κ A J E R N g) (hk : 0 ≤ k) (hk' : k ≤ k₁) {s r R₁ L y : ℝ}
    (hs : s ∈ Icc 0 (J * R)) (hr : 0 < r) (hsr : s ≤ r) (hrR : r ≤ R₁)
    (hy : |y| ≤ A * R / 20) (hgood : y ∉ badHeights (g 0) (A * R) (k₁ + 3) R₁ L)
    (hbig : 2 * (N + L + 2) ≤ r) (hA : (k₁ + 4) * r ≤ A * R) :
    ∃ q : ℂ, r ≤ q.re ∧ q.re ≤ (k₁ + 4) * r ∧ |q.im - y| ≤ 2 * r ∧ exp (-(L + 1)) ≤ ‖g s q‖ := by
  have h1 : ∃ z, dist z (diskCenter (k₁ + 3) r y) < r / 4 ∧ exp (-L) ≤ ‖g 0 z‖ := by
    by_contra hcon
    push_neg at hcon
    exact hgood ⟨hy, r, hr, hrR, hcon⟩
  obtain ⟨u, hu, hlow⟩ := h1
  rw [dist_eq_norm] at hu
  have hre := (Complex.abs_re_le_norm _).trans_lt hu
  have him := (Complex.abs_im_le_norm _).trans_lt hu
  have e1 : (diskCenter (k₁ + 3) r y).re = (k₁ + 3) * r := rfl
  have e2 : (diskCenter (k₁ + 3) r y).im = y := rfl
  rw [Complex.sub_re, e1, abs_lt] at hre
  rw [Complex.sub_im, e2] at him
  have hks : k * s ≤ k₁ * r := mul_le_mul hk' hsr hs.1 (hk.trans hk')
  have hks0 : 0 ≤ k * s := mul_nonneg hk hs.1
  obtain ⟨y', hy', hb⟩ := h.back s hs r hr hsr u (by nlinarith) (by nlinarith)
  refine ⟨⟨u.re - k * s, y'⟩, by simp only; nlinarith, by simp only; nlinarith, ?_, ?_⟩
  · calc |y' - y| = |(y' - u.im) + (u.im - y)| := by congr 1; ring
      _ ≤ r + r / 4 := (abs_add_le _ _).trans (add_le_add hy' him.le)
      _ ≤ _ := by linarith
  · have e3 : 2 * exp (N - r / 2) ≤ exp (-L) / 2 := by
      have e4 : exp (N - r / 2) ≤ exp (-L) * exp (-2) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have e5 : exp (-2 : ℝ) ≤ 1 / 4 := by
        have : exp (-2 : ℝ) = exp (-1) * exp (-1) := by rw [← exp_add]; norm_num
        rw [this]; nlinarith [exp_neg_one_le, exp_pos (-1 : ℝ)]
      nlinarith [exp_pos (-L)]
    have e6 : exp (-(L + 1)) ≤ exp (-L) / 2 := by
      rw [neg_add, exp_add]
      nlinarith [exp_pos (-L), exp_neg_one_le]
    linarith

/-- Size of the two halves near a point reached at a good height. -/
theorem Half.sized_hit_pair (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G)
    {s r ρ N' : ℝ} {w q q' : ℂ} (n : ℕ) (hc : 0 ≤ c) (hs : s ∈ Icc 0 (J * R)) (hρ : 0 < ρ)
    (hρr : 32 * ρ ≤ r) (hN : N ≤ N') (hN' : 0 < N') (hA : (k₁ + 5) * r ≤ A * R)
    (hw : |w.re| ≤ c * s - 32 * ρ) (hwr : |w.re| ≤ r) (hk₁ : 0 ≤ k₁)
    (hq : r ≤ q.re ∧ q.re ≤ (k₁ + 4) * r ∧ |q.im - w.im| ≤ 2 * r ∧ exp (-N') ≤ ‖g s q‖)
    (hq' : r ≤ q'.re ∧ q'.re ≤ (k₁ + 4) * r ∧ |q'.im - w.im| ≤ 2 * r ∧ exp (-N') ≤ ‖G s q'‖)
    (hn : (k₁ + 7) * r ≤ 3 * ρ * n) :
    Sized (g s) w ρ 0 (245 ^ n * N') ∧ Sized (refl G s) w ρ 0 (245 ^ n * N') := by
  have hcs : 0 ≤ c * s := mul_nonneg hc hs.1
  have hr : 0 < r := by linarith
  have hkr : 0 ≤ k₁ * r := by positivity
  have hd {p v : ℂ} (h1 : r ≤ p.re) (h2 : p.re ≤ (k₁ + 4) * r) (h3 : |p.im - v.im| ≤ 2 * r)
      (h4 : |v.re| ≤ r) : ‖v - p‖ ≤ 3 * ρ * n := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ hn)
    rw [Complex.sub_re, Complex.sub_im, abs_sub_comm v.im]
    have h5 : |v.re - p.re| ≤ r + (k₁ + 4) * r := by
      rw [abs_le] at h4 ⊢
      constructor <;> linarith
    linarith
  refine h.sized_both h' hs hρ hN hN' n hw (by nlinarith) (by linarith [hq.1]) (by linarith [hq.2.1])
    (by linarith [hq'.1]) (by linarith [hq'.2.1]) hq.2.2.2 hq'.2.2.2
    (hd hq.1 hq.2.1 hq.2.2.1 hwr) (hd hq'.1 hq'.2.1 (by simpa using hq'.2.2.1) (by simpa using hwr))

/-- Size of the solution near a point reached at a good height, to the right. -/
theorem Half.sized_hit_solo (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G)
    {s r ρ L : ℝ} {w q : ℂ} (n : ℕ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hs : s ∈ Icc 0 (J * R))
    (hρ : 0 < ρ) (hρr : 32 * ρ ≤ r) (hN : N ≤ L) (hN0 : 0 < N) (hA : (k₁ + 5) * r ≤ A * R)
    (hw : 32 * ρ ≤ w.re) (hwr : w.re ≤ r) (hk₁ : 0 ≤ k₁) (hbig : N + L + 3 ≤ κ * r)
    (hq : r ≤ q.re ∧ q.re ≤ (k₁ + 4) * r ∧ |q.im - w.im| ≤ 2 * r ∧ exp (-(L + 1)) ≤ ‖g s q‖)
    (hn : (k₁ + 7) * r ≤ 3 * ρ * n) :
    Sized (solo k g G s) w ρ 0 (245 ^ n * (L + 2)) := by
  have hr : 0 < r := by linarith
  have hkr : 0 ≤ k₁ * r := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hlow : exp (-(L + 2)) ≤ ‖solo k g G s q‖ := by
    have e1 := h'.opp s hs (-q) (by rw [Complex.neg_re]; linarith)
    have e2 : ‖Complex.exp (-2 * k * q) * refl G s q‖ ≤ exp (-(L + 3)) := by
      rw [show (-2 * k * q : ℂ) = 2 * k * -q by ring]
      refine e1.trans (exp_le_exp.mpr ?_)
      rw [Complex.neg_re]
      nlinarith [mul_le_mul_of_nonneg_left h1 hκ]
    have e3 : ‖g s q‖ - ‖Complex.exp (-2 * k * q) * refl G s q‖ ≤ ‖solo k g G s q‖ := by
      have := norm_sub_le (solo k g G s q) (Complex.exp (-2 * k * q) * refl G s q)
      rw [solo, add_sub_cancel_right] at this
      rw [solo]; linarith
    refine le_trans ?_ e3
    have e4 : exp (-(L + 2)) = exp (-(L + 1)) * exp (-1) := by rw [← exp_add]; congr 1; ring
    have e5 : exp (-(L + 3)) = exp (-(L + 1)) * (exp (-1) * exp (-1)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have e6 := exp_neg_one_le
    have e7 : exp (-1 : ℝ) + exp (-1) * exp (-1) ≤ 1 := by nlinarith [exp_pos (-1 : ℝ)]
    have e8 := mul_le_mul_of_nonneg_left e7 (exp_pos (-(L + 1))).le
    rw [e4]
    rw [e5] at e2
    linarith
  refine h.sized_solo h' hc hκ hs hρ (by linarith) (by linarith) n hw (by nlinarith) (by linarith)
    (by nlinarith) hlow ?_
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ hn)
  rw [Complex.sub_re, Complex.sub_im, abs_sub_comm w.im]
  have h5 : |w.re - q.re| ≤ r + (k₁ + 4) * r := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- The last piece of a path inside a disc about its end point. -/
theorem last_piece {Z : ℝ → ℂ} {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 < ρ) (hZ : ContinuousOn Z (Icc 0 t))
    (h0 : ρ < ‖Z 0 - Z t‖) : ∃ t' ∈ Icc (max 0 (t - ρ)) t,
      (∀ s ∈ Icc t' t, Z s ∈ closedBall (Z t) ρ) ∧ (ρ ≤ t - t' ∨ ρ = ‖Z t' - Z t‖) := by
  set a := max 0 (t - ρ) with ha
  have hat : a ≤ t := max_le ht (by linarith)
  have hsub : Icc a t ⊆ Icc 0 t := Icc_subset_Icc_left (le_max_left _ _)
  have hφ : ContinuousOn (fun s ↦ ‖Z s - Z t‖) (Icc a t) :=
    ((hZ.mono hsub).sub continuousOn_const).norm
  by_cases hin : ∀ s ∈ Icc a t, Z s ∈ closedBall (Z t) ρ
  · refine ⟨a, left_mem_Icc.mpr hat, hin, Or.inl ?_⟩
    rcases max_choice 0 (t - ρ) with h | h
    · exfalso
      have h1 := mem_closedBall_iff_norm.mp (hin a (left_mem_Icc.mpr hat))
      rw [ha, h] at h1
      exact absurd h1 (not_le.mpr h0)
    · rw [ha, h]; linarith
  · push_neg at hin
    obtain ⟨p, hp, hpo⟩ := hin
    rw [mem_closedBall_iff_norm, not_le] at hpo
    obtain ⟨t', ht', h1, h2⟩ := exists_last (φ := fun s ↦ ‖Z s - Z t‖) hp.2
      (hφ.mono (Icc_subset_Icc_left hp.1)) hpo.le (by simp [hρ.le])
    exact ⟨t', ⟨hp.1.trans ht'.1, ht'.2⟩, fun s hs ↦ mem_closedBall_iff_norm.mpr (h2 s hs),
      Or.inr h1.symm⟩

end MMSE.Bounded
