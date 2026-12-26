import Bounded.Transfer
import Bounded.Height
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.ODE.Gronwall

/-! At a maximum point of `|G|` on a disc, the derivatives of `G` are controlled by the
number of zeros. The bound comes from the three circles theorem and Cauchy's estimate. -/

noncomputable section
open Set Metric Real Complex.HadamardThreeLines

namespace MMSE.Bounded

variable {G h : ℂ → ℂ} {c : ℂ} {ρ m Λ b : ℝ} {N : ℕ}

/-- Growth of the maximum between two circles. -/
theorem three_circles (hρ : 0 < ρ) (hm : 0 ≤ m) (hΛ : 0 ≤ Λ)
    (hG : DifferentiableOn ℂ G (ball c (3 * ρ)))
    (h1 : ∀ z ∈ closedBall c ρ, ‖G z‖ ≤ m) (h2 : ∀ z ∈ closedBall c (2 * ρ), ‖G z‖ ≤ m * exp Λ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall c (ρ * (1 + s))) :
    ‖G z‖ ≤ m * exp (2 * Λ * s) := by
  have hl2 : 1 / 2 < log 2 := by linarith [log_two_gt_d9]
  have hl0 : 0 < log 2 := by linarith
  have hexp : 1 ≤ exp (2 * Λ * s) := one_le_exp (by have := hs.1; positivity)
  rcases le_or_gt ‖z - c‖ ρ with hle | hlt
  · exact (h1 z (mem_closedBall_iff_norm.mpr hle)).trans (le_mul_of_one_le_right hm hexp)
  have hzn : ‖z - c‖ ≤ ρ * (1 + s) := mem_closedBall_iff_norm.mp hz
  have hz0 : z - c ≠ 0 := norm_pos_iff.mp (hρ.trans hlt)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hlc : ((log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  let f : ℂ → ℂ := fun w ↦ G (c + ρ * Complex.exp (w * (log 2 : ℝ)))
  have hnorm (w : ℂ) : ‖(c + ρ * Complex.exp (w * (log 2 : ℝ))) - c‖ = ρ * exp (w.re * log 2) := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_exp, Complex.re_mul_ofReal]
  have hin {w : ℂ} (hw : w.re ≤ 1) :
      c + ρ * Complex.exp (w * (log 2 : ℝ)) ∈ closedBall c (2 * ρ) := by
    rw [mem_closedBall_iff_norm, hnorm]
    have : exp (w.re * log 2) ≤ exp (log 2) :=
      exp_le_exp.mpr (mul_le_of_le_one_left hl0.le hw)
    rw [exp_log two_pos] at this
    nlinarith
  have hsub : closedBall c (2 * ρ) ⊆ ball c (3 * ρ) := closedBall_subset_ball (by linarith)
  have hcl : closure (verticalStrip 0 1) ⊆ {w : ℂ | w.re ≤ 1} :=
    closure_minimal (fun w hw ↦ hw.2.le) (isClosed_le Complex.continuous_re continuous_const)
  have hd : DiffContOnCl ℂ f (verticalStrip 0 1) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    exact ((hG.differentiableAt (isOpen_ball.mem_nhds (hsub (hin (hcl hw))))).comp w
      (by fun_prop)).differentiableWithinAt
  let w : ℂ := Complex.log ((z - c) / ρ) / (log 2 : ℝ)
  have hwz : c + ρ * Complex.exp (w * (log 2 : ℝ)) = z := by
    simp only [w]
    rw [div_mul_cancel₀ _ hlc, Complex.exp_log (div_ne_zero hz0 hρc), mul_div_cancel₀ _ hρc]
    ring
  have hwre : w.re = log (‖z - c‖ / ρ) / log 2 := by
    simp only [w]
    rw [Complex.div_ofReal_re, Complex.log_re, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  have hw0 : 0 ≤ w.re := by
    rw [hwre]; exact div_nonneg (log_nonneg ((one_le_div hρ).mpr hlt.le)) hl0.le
  have hws : w.re ≤ 2 * s := by
    rw [hwre, div_le_iff₀ hl0]
    have h3 : log (‖z - c‖ / ρ) ≤ ‖z - c‖ / ρ - 1 :=
      log_le_sub_one_of_pos (div_pos (hρ.trans hlt) hρ)
    have h4 : ‖z - c‖ / ρ ≤ 1 + s := by rw [div_le_iff₀ hρ]; linarith
    nlinarith [hs.1]
  have hw1 : w.re ≤ 1 := by
    rw [hwre, div_le_one hl0]
    refine log_le_log (div_pos (hρ.trans hlt) hρ) ?_
    rw [div_le_iff₀ hρ]; nlinarith [hs.2]
  have h5 := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := w) (a := m)
    (b := m * exp Λ) ⟨hw0, hw1⟩ hd ⟨m * exp Λ, by
      rintro _ ⟨v, hv, rfl⟩
      exact h2 _ (hin hv.2)⟩ (fun v hv ↦ h1 _ (by
        have hv' : v.re = 0 := hv
        rw [mem_closedBall_iff_norm, hnorm, hv', zero_mul, exp_zero, mul_one]))
    fun v hv ↦ h2 _ (hin (le_of_eq hv))
  have h6 : f w = G z := congrArg G hwz
  rw [h6] at h5
  refine h5.trans ?_
  rw [mul_rpow hm (exp_pos _).le, ← exp_mul, ← mul_assoc]
  refine mul_le_mul (le_of_eq ?_) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hm
  rw [← rpow_add_of_nonneg hm (by linarith) hw0, sub_add_cancel, rpow_one]

/-- The derivatives at a maximum point. -/
theorem deriv_le_of_max (hρ : 0 < ρ) (hΛ : 1 ≤ Λ) (hG : DifferentiableOn ℂ G (ball c (3 * ρ)))
    {w : ℂ} (hw : w ∈ closedBall c ρ) (h1 : ∀ z ∈ closedBall c ρ, ‖G z‖ ≤ ‖G w‖)
    (h2 : ∀ z ∈ closedBall c (2 * ρ), ‖G z‖ ≤ ‖G w‖ * exp Λ) :
    ‖deriv G w‖ ≤ 8 * Λ / ρ * ‖G w‖ ∧ ‖deriv (deriv G) w‖ ≤ 16 * (Λ / ρ) ^ 2 * ‖G w‖ := by
  have hΛ0 : 0 < Λ := by linarith
  have hs : (1 / Λ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hΛ0]; exact hΛ⟩
  have hR : 0 < ρ / Λ := by positivity
  have hRρ : ρ / Λ ≤ ρ := div_le_self hρ.le hΛ
  have hw' := mem_closedBall_iff_norm.mp hw
  have hin : closedBall w (ρ / Λ) ⊆ closedBall c (ρ * (1 + 1 / Λ)) := fun z hz ↦ by
    rw [mem_closedBall_iff_norm] at hz ⊢
    calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by congr 1; ring
      _ ≤ ρ / Λ + ρ := (norm_add_le _ _).trans (add_le_add hz hw')
      _ = _ := by ring
  have hb : ∀ z ∈ sphere w (ρ / Λ), ‖G z‖ ≤ ‖G w‖ * 8 := fun z hz ↦ by
    refine (three_circles hρ (norm_nonneg _) hΛ0.le hG h1 h2 hs
      (hin (sphere_subset_closedBall hz))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show 2 * Λ * (1 / Λ) = 1 + 1 by field_simp; norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have hd : DiffContOnCl ℂ G (ball w (ρ / Λ)) := by
    refine (hG.mono ?_).diffContOnCl
    refine closure_ball_subset_closedBall.trans (hin.trans (closedBall_subset_ball ?_))
    have := hs.2
    nlinarith
  have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hR hd hb
  have h4 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hd hb
  rw [iteratedDeriv_one] at h3
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h4
  constructor
  · refine h3.trans (le_of_eq ?_)
    simp only [Nat.factorial_one, Nat.cast_one, pow_one]
    field_simp
  · refine h4.trans (le_of_eq ?_)
    simp only [Nat.factorial, Nat.cast_mul]
    push_cast
    field_simp
    ring

/-- Growth of a function without zeros from its logarithmic derivative. -/
theorem norm_le_of_logDeriv (hh : DifferentiableOn ℂ h (ball c ρ))
    (h0 : ∀ z ∈ ball c ρ, h z ≠ 0) (hb : ∀ z ∈ ball c ρ, ‖logDeriv h z‖ ≤ b) {z w : ℂ}
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) : ‖h w‖ ≤ exp (b * ‖w - z‖) * ‖h z‖ := by
  let u : ℝ → ℂ := fun s ↦ z + s * (w - z)
  have hu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : u s ∈ ball c ρ := by
    have h1 := (convex_ball c ρ).add_smul_sub_mem hz hw hs
    simpa [u, Complex.real_smul] using h1
  have hud (s : ℝ) : HasDerivAt u (w - z) s := by
    have := (((hasDerivAt_id s).ofReal_comp).mul_const (w - z)).const_add z
    simpa [u] using this
  have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s ↦ h (u s))
    (f' := fun s ↦ deriv h (u s) * (w - z)) (δ := ‖h z‖) (K := b * ‖w - z‖)
    (ε := 0) (a := 0) (b := 1)
    (fun s hs ↦ (((hh.differentiableAt (isOpen_ball.mem_nhds (hu s hs))).hasDerivAt.comp s
      (hud s)).continuousAt).continuousWithinAt)
    (fun s hs ↦ ((hh.differentiableAt (isOpen_ball.mem_nhds
      (hu s (Ico_subset_Icc_self hs)))).hasDerivAt.comp s (hud s)).hasDerivWithinAt)
    (by simp [u]) (fun s hs ↦ by
      have h3 := hu s (Ico_subset_Icc_self hs)
      have h4 := hb _ h3
      rw [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (h0 _ h3))] at h4
      rw [add_zero, norm_mul]
      calc _ ≤ b * ‖h (u s)‖ * ‖w - z‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ = _ := by ring) 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0, sub_zero, mul_one, mul_comm] at h2
  simpa [u] using h2

/-- A point of a small disc at which the product of the distances to given points is large,
relative to the values in a larger disc. -/
theorem exists_far_disc {n : ℕ} (p : Fin n → ℂ) (hρ : 0 < ρ) {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    {w₀ : ℂ} (hw₀ : closedBall w₀ σ ⊆ closedBall c (2 * ρ)) :
    ∃ w ∈ closedBall w₀ σ, ∀ z ∈ closedBall c (2 * ρ),
      ∏ i, ‖z - p i‖ ≤ (36 * ρ / σ) ^ n * ∏ i, ‖w - p i‖ := by
  let q : Fin n → ℝ := fun i ↦ if ‖p i - c‖ ≤ 4 * ρ then (p i - w₀).im else -σ
  obtain ⟨y, hy, hprod⟩ := exists_far q 0 hσ
  rw [zero_add] at hy
  rw [Fintype.card_fin] at hprod
  let w : ℂ := w₀ + y * Complex.I
  have hw : w ∈ closedBall w₀ σ := by
    rw [mem_closedBall_iff_norm]
    simp only [w]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hy.1]
    exact hy.2
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  have hwc := mem_closedBall_iff_norm.mp (hw₀ hw)
  have hzc := mem_closedBall_iff_norm.mp hz
  have h1 (i : Fin n) : |y - q i| * ‖z - p i‖ ≤ 6 * ρ * ‖w - p i‖ := by
    simp only [q]
    split_ifs with hi
    · have h2 : |y - (p i - w₀).im| ≤ ‖w - p i‖ := by
        have h3 : y - (p i - w₀).im = (w - p i).im := by simp [w]; ring
        rw [h3]; exact Complex.abs_im_le_norm _
      have h4 : ‖z - p i‖ ≤ 6 * ρ := by
        calc ‖z - p i‖ = ‖(z - c) - (p i - c)‖ := by congr 1; ring
          _ ≤ 2 * ρ + 4 * ρ := (norm_sub_le _ _).trans (add_le_add hzc hi)
          _ = _ := by ring
      calc _ ≤ ‖w - p i‖ * (6 * ρ) := mul_le_mul h2 h4 (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    · push_neg at hi
      have h2 : |y - -σ| ≤ 2 * ρ := by
        rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
      have h3 : ‖z - p i‖ ≤ 2 * ρ + ‖p i - c‖ := by
        calc ‖z - p i‖ = ‖(z - c) - (p i - c)‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hzc le_rfl)
      have h4 : ‖p i - c‖ - 2 * ρ ≤ ‖w - p i‖ := by
        have : ‖p i - c‖ ≤ ‖w - c‖ + ‖w - p i‖ := by
          calc ‖p i - c‖ = ‖(w - c) - (w - p i)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        linarith
      calc _ ≤ 2 * ρ * ‖z - p i‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ _ := by nlinarith
  have h2 : (∏ i, |y - q i|) * ∏ i, ‖z - p i‖ ≤ (6 * ρ) ^ n * ∏ i, ‖w - p i‖ := by
    rw [← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ h1 i).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : (σ / 6) ^ n * ∏ i, ‖z - p i‖ ≤ (6 * ρ) ^ n * ∏ i, ‖w - p i‖ :=
    (mul_le_mul_of_nonneg_right hprod (by positivity)).trans h2
  have h4 : (36 * ρ / σ) ^ n = ((σ / 6) ^ n)⁻¹ * (6 * ρ) ^ n := by
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp; ring
  rw [h4, mul_assoc, le_inv_mul_iff₀ (by positivity)]
  exact h3

/-- The values in a disc are controlled by the value at one point of a smaller disc. -/
theorem Represented.max_ratio (hG : Represented G c (3 * ρ) N b) (hb : 0 ≤ b) (hρ : 0 < ρ)
    {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) {w₀ : ℂ} (hw₀ : closedBall w₀ σ ⊆ closedBall c (2 * ρ)) :
    ∃ w ∈ closedBall w₀ σ, G w ≠ 0 ∧ ∀ z ∈ closedBall c (2 * ρ),
      ‖G z‖ ≤ exp (N * log (36 * ρ / σ) + 4 * ρ * b) * ‖G w‖ := by
  obtain ⟨n, p, h, hn, hh, heq, h0, hl⟩ := hG
  have hsub : closedBall c (2 * ρ) ⊆ ball c (3 * ρ) := closedBall_subset_ball (by linarith)
  obtain ⟨w, hw, hfar⟩ := exists_far_disc p hρ hσ hσρ hw₀
  have hq : 1 ≤ 36 * ρ / σ := by rw [one_le_div hσ]; linarith
  have hmain : ∀ z ∈ closedBall c (2 * ρ),
      ‖G z‖ ≤ exp (N * log (36 * ρ / σ) + 4 * ρ * b) * ‖G w‖ := fun z hz ↦ by
    have hzb := hsub hz
    have hwb := hsub (hw₀ hw)
    rw [heq z hzb, heq w hwb, norm_mul, norm_mul, norm_prod, norm_prod, exp_add,
      mul_comm (N : ℝ), Real.exp_mul, exp_log (by positivity), rpow_natCast]
    have h1 : ‖h z‖ ≤ exp (4 * ρ * b) * ‖h w‖ := by
      refine (norm_le_of_logDeriv hh h0 hl hwb hzb).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _))
      have : ‖z - w‖ ≤ 4 * ρ := by
        calc ‖z - w‖ = ‖(z - c) - (w - c)‖ := by congr 1; ring
          _ ≤ 2 * ρ + 2 * ρ := (norm_sub_le _ _).trans
            (add_le_add (mem_closedBall_iff_norm.mp hz) (mem_closedBall_iff_norm.mp (hw₀ hw)))
          _ = _ := by ring
      nlinarith
    have h2 : ∏ i, ‖z - p i‖ ≤ (36 * ρ / σ) ^ N * ∏ i, ‖w - p i‖ :=
      (hfar z hz).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hn) (by positivity))
    calc _ ≤ ((36 * ρ / σ) ^ N * ∏ i, ‖w - p i‖) * (exp (4 * ρ * b) * ‖h w‖) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨w, hw, fun hGw ↦ ?_, hmain⟩
  -- otherwise the function vanishes on a disc
  have h1 : ∀ z ∈ closedBall c (2 * ρ), G z = 0 := fun z hz ↦ by
    have := hmain z hz
    rw [hGw, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  obtain ⟨z, hz, hz'⟩ := exists_far_disc (c := c) p hρ hρ le_rfl (w₀ := c)
    (closedBall_subset_closedBall (by linarith))
  have hz2 : z ∈ closedBall c (2 * ρ) := closedBall_subset_closedBall (by linarith) hz
  have h2 := h1 z hz2
  rw [heq z (hsub hz2), mul_eq_zero, or_iff_left (h0 z (hsub hz2))] at h2
  have h3 : ∏ i, ‖z - p i‖ = 0 := by rw [← norm_prod, h2, norm_zero]
  -- a point far from all the given ones
  obtain ⟨y, hy, hy'⟩ := exists_far (fun i ↦ (p i - c).im) 0 hρ
  rw [zero_add] at hy
  have hyc : c + y * Complex.I ∈ closedBall c (2 * ρ) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hy.1]
    linarith [hy.2]
  have h4 := hz' _ hyc
  rw [h3, mul_zero] at h4
  have h5 : ∏ i, |y - (p i - c).im| ≤ ∏ i, ‖c + y * Complex.I - p i‖ :=
    Finset.prod_le_prod (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
      have h6 : y - (p i - c).im = (c + y * Complex.I - p i).im := by simp; ring
      rw [h6]; exact Complex.abs_im_le_norm _
  have h7 : 0 < (ρ / 6) ^ Fintype.card (Fin n) := by positivity
  linarith

end MMSE.Bounded
