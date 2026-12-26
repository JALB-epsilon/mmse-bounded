import Bounded.Regular
import Bounded.Exceptional
import Bounded.Height
import Mathlib.Analysis.ODE.Gronwall

/-! Functions with a two sided size bound in a disc: representation at every nearby point and
lower bounds along whole horizontal lines. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {G G₁ G₂ : ℂ → ℂ} {c : ℂ} {r B B₁ B₂ M : ℝ}

/-- Upper bound `exp (B + M)` on a large disc, and lower bound `exp (B - M)` at one point near
the center. -/
structure Sized (G : ℂ → ℂ) (c : ℂ) (r B M : ℝ) : Prop where
  diff : DifferentiableOn ℂ G (ball c (32 * r))
  upper : ∀ z ∈ ball c (32 * r), ‖G z‖ ≤ exp (B + M)
  lower : ∃ w ∈ closedBall c r, exp (B - M) ≤ ‖G w‖

/-- Factors at zeros at distance at most `17 r`, and a function of controlled size. -/
theorem Sized.factors (hG : Sized G c r B M) (hr : 0 < r) (hM : 0 < M) :
    ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), (n : ℝ) ≤ 10 * M ∧
      DifferentiableOn ℂ h (ball c (6 * r)) ∧
      (∀ z ∈ ball c (6 * r), G z = (∏ i, (z - p i)) * h z) ∧
      (∀ z ∈ ball c (6 * r), h z ≠ 0) ∧ (∀ z ∈ ball c (6 * r), ‖logDeriv h z‖ ≤ 24 * M / r) ∧
      (∀ i, p i ∈ closedBall c (12 * r)) ∧
      ∀ z ∈ closedBall c (5 * r), exp (B - 145 * M) * ∏ i, (‖z - p i‖ / (17 * r)) ≤ ‖G z‖ := by
  obtain ⟨w, hw, hlow⟩ := hG.lower
  rw [mem_closedBall_iff_norm] at hw
  -- translate to the origin and normalize
  let K : ℂ → ℂ := fun z ↦ (exp (-B) : ℝ) * G (z + c)
  have hK : ∀ z, ‖K z‖ = exp (-B) * ‖G (z + c)‖ := fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have hmem {s : ℝ} {z : ℂ} : z + c ∈ ball c s ↔ z ∈ ball (0 : ℂ) s := by
    rw [mem_ball_iff_norm, mem_ball_zero_iff, add_sub_cancel_right]
  have hKd : DifferentiableOn ℂ K (ball 0 (32 * r)) :=
    (hG.diff.comp (by fun_prop) fun z hz ↦ hmem.mpr hz).const_mul _
  obtain ⟨n, p, h, hd, hn, h0, hb⟩ := local_representation (M := M) (M' := M) (w := w - c) hr
    (by linarith) hKd (fun z hz ↦ by
      rw [hK, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add]
      exact hG.upper _ (hmem.mpr hz)) hw (by
      rw [hK, sub_add_cancel, exp_neg B, le_inv_mul_iff₀ (exp_pos _), ← exp_add]
      exact hlow)
  have hsub {z : ℂ} (hz : z ∈ ball c (6 * r)) : z - c ∈ ball (0 : ℂ) (6 * r) := by
    rwa [← hmem, sub_add_cancel]
  have h6 {z : ℂ} (hz : z ∈ ball (0 : ℂ) (6 * r)) : z ∈ ball (0 : ℂ) (32 * r) :=
    ball_subset_ball (by linarith) hz
  have hh0 {z : ℂ} (hz : z ∈ ball (0 : ℂ) (6 * r)) : h z ≠ 0 :=
    h0 z (by linarith [mem_ball_zero_iff.mp hz])
  have hGK (z : ℂ) : G z = (exp B : ℝ) * K (z - c) := by
    simp only [K, sub_add_cancel]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← exp_add, add_neg_cancel, exp_zero]
    simp
  have heB : ((exp B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (exp_pos B).ne'
  have hhd : DifferentiableOn ℂ h (ball 0 (6 * r)) := hd.diff.mono fun z hz ↦ h6 hz
  have hshift (z : ℂ) : ∏ i, (z - (p i + c)) = ∏ i, (z - c - p i) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  have hshift' (z : ℂ) : ∏ i, ‖z - (p i + c)‖ = ∏ i, ‖z - c - p i‖ :=
    Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  refine ⟨n, fun i ↦ p i + c, fun z ↦ (exp B : ℝ) * h (z - c), by linarith,
    (hhd.comp (by fun_prop) fun z hz ↦ hsub hz).const_mul _, fun z hz ↦ ?_,
    fun z hz ↦ mul_ne_zero heB (hh0 (hsub hz)), fun z hz ↦ ?_, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hGK, hd.eq _ (h6 (hsub hz)), hshift]
    ring
  · have h1 : logDeriv (fun z ↦ ((exp B : ℝ) : ℂ) * h (z - c)) z = logDeriv h (z - c) := by
      rw [logDeriv_const_mul z _ heB, logDeriv_apply, logDeriv_apply]
      congr 1
      exact deriv_comp_sub_const _ _ _
    rw [h1]
    refine (hb _ (mem_ball_zero_iff.mp (hsub hz))).trans (le_of_eq ?_)
    ring
  · rw [mem_closedBall_iff_norm, add_sub_cancel_right]; exact hd.bound i
  · -- compare with the value at the good point
    have hz' : ‖z - c‖ ≤ 5 * r := mem_closedBall_iff_norm.mp hz
    have hzb : z - c ∈ ball (0 : ℂ) (6 * r) := by rw [mem_ball_zero_iff]; linarith
    have hwb : w - c ∈ ball (0 : ℂ) (6 * r) := by rw [mem_ball_zero_iff]; linarith
    have hlog : ‖h (w - c)‖ ≤ exp (144 * M) * ‖h (z - c)‖ := by
      -- integrate the logarithmic derivative along the segment
      let u : ℝ → ℂ := fun s ↦ (z - c) + s * ((w - c) - (z - c))
      have hu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : u s ∈ ball (0 : ℂ) (6 * r) := by
        have h1 := (convex_ball (0 : ℂ) (6 * r)).add_smul_sub_mem hzb hwb hs
        simpa [u, Complex.real_smul] using h1
      have hud (s : ℝ) : HasDerivAt u ((w - c) - (z - c)) s := by
        have := (((hasDerivAt_id s).ofReal_comp).mul_const ((w - c) - (z - c))).const_add (z - c)
        simpa [u] using this
      have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s ↦ h (u s))
        (f' := fun s ↦ deriv h (u s) * ((w - c) - (z - c))) (δ := ‖h (z - c)‖) (K := 144 * M)
        (ε := 0) (a := 0) (b := 1)
        (fun s hs ↦ (((hhd.differentiableAt (isOpen_ball.mem_nhds (hu s hs))).hasDerivAt.comp s
          (hud s)).continuousAt).continuousWithinAt)
        (fun s hs ↦ ((hhd.differentiableAt (isOpen_ball.mem_nhds
          (hu s (Ico_subset_Icc_self hs)))).hasDerivAt.comp s (hud s)).hasDerivWithinAt)
        (by simp [u]) (fun s hs ↦ by
          have h3 := hu s (Ico_subset_Icc_self hs)
          have h4 := hb _ (mem_ball_zero_iff.mp h3)
          rw [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hh0 h3))] at h4
          rw [add_zero, norm_mul]
          have h5 : ‖(w - c) - (z - c)‖ ≤ 6 * r := (norm_sub_le _ _).trans (by linarith)
          calc _ ≤ 12 * (M + M) / r * ‖h (u s)‖ * (6 * r) :=
                mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
            _ = _ := by field_simp; ring) 1 (right_mem_Icc.mpr zero_le_one)
      rw [gronwallBound_ε0, sub_zero, mul_one, mul_comm] at h2
      simpa [u] using h2
    have hKw : exp (-M) ≤ ‖K (w - c)‖ := by
      rw [hK, sub_add_cancel, exp_neg B, le_inv_mul_iff₀ (exp_pos _), ← exp_add]
      exact hlow
    have h17 : (0 : ℝ) < 17 * r := by positivity
    have hKw' : ‖K (w - c)‖ ≤ (17 * r) ^ n * ‖h (w - c)‖ := by
      rw [hd.eq _ (h6 hwb), norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc _ ≤ ∏ _i : Fin n, 17 * r := Finset.prod_le_prod (fun i _ ↦ norm_nonneg _) fun i _ ↦
            (norm_sub_le _ _).trans (by linarith [hd.bound i])
        _ = _ := by simp
    rw [hGK, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos B).le, hd.eq _ (h6 hzb),
      norm_mul, norm_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hshift']
    have hP : 0 ≤ ∏ i, ‖z - c - p i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
    have h7 : exp (-(145 * M)) ≤ (17 * r) ^ n * ‖h (z - c)‖ := by
      have h8 := hKw.trans (hKw'.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
      rw [show -(145 * M) = -M - 144 * M by ring, exp_sub, div_le_iff₀ (exp_pos _)]
      linarith
    rw [sub_eq_add_neg, exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

theorem Sized.represented (hG : Sized G c r B M) (hr : 0 < r) (hM : 0 < M) :
    Represented G c (6 * r) ⌊10 * M⌋₊ (24 * M / r) := by
  obtain ⟨n, p, h, hn, hd, heq, h0, hb, -⟩ := hG.factors hr hM
  exact ⟨n, p, h, Nat.le_floor hn, hd, heq, h0, hb⟩

/-- A horizontal line on which two functions are not small. -/
theorem Sized.common_height (hG₁ : Sized G₁ c r B₁ M) (hG₂ : Sized G₂ c r B₂ M) (hr : 0 < r)
    (hM : 0 < M) (y₀ : ℝ) : ∃ y ∈ Icc y₀ (y₀ + r), ∀ z ∈ closedBall c (5 * r), z.im = y →
      exp (B₁ - 245 * M) ≤ ‖G₁ z‖ ∧ exp (B₂ - 245 * M) ≤ ‖G₂ z‖ := by
  obtain ⟨n, p, -, hn, -, -, -, -, hp, hz⟩ := hG₁.factors hr hM
  obtain ⟨n', p', -, hn', -, -, -, -, hp', hz'⟩ := hG₂.factors hr hM
  obtain ⟨y, hy, hfar⟩ := exists_far (Sum.elim (fun i ↦ (p i).im) fun i ↦ (p' i).im) y₀ hr
  refine ⟨y, hy, fun z hzb hzy ↦ ?_⟩
  have h17 : (0 : ℝ) < 17 * r := by positivity
  rw [Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hfar
  simp only [Sum.elim_inl, Sum.elim_inr] at hfar
  have him (q : ℂ) : |y - q.im| ≤ ‖z - q‖ := by
    rw [← hzy, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hle {q : ℂ} (hq : q ∈ closedBall c (12 * r)) : ‖z - q‖ / (17 * r) ≤ 1 := by
    rw [div_le_one h17]
    calc _ = ‖(z - c) - (q - c)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by
        linarith [mem_closedBall_iff_norm.mp hzb, mem_closedBall_iff_norm.mp hq])
  set P := ∏ i, (‖z - p i‖ / (17 * r)) with hPdef
  set P' := ∏ i, (‖z - p' i‖ / (17 * r)) with hPdef'
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ by positivity
  have hP0' : 0 ≤ P' := Finset.prod_nonneg fun i _ ↦ by positivity
  have hP1 : P ≤ 1 := Finset.prod_le_one (fun i _ ↦ by positivity) fun i _ ↦ hle (hp i)
  have hP1' : P' ≤ 1 := Finset.prod_le_one (fun i _ ↦ by positivity) fun i _ ↦ hle (hp' i)
  have hPP : exp (-(100 * M)) ≤ P * P' := by
    have e1 : (r / 6 / (17 * r)) ^ (n + n') ≤ P * P' := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine hfar.trans ?_
      have e2 {m : ℕ} (q : Fin m → ℂ) : ∏ i, |y - (q i).im| ≤
          (∏ i, (‖z - q i‖ / (17 * r))) * (17 * r) ^ m := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          div_mul_cancel₀ _ (by positivity)]
        exact Finset.prod_le_prod (fun i _ ↦ abs_nonneg _) fun i _ ↦ him _
      refine (mul_le_mul (e2 p) (e2 p') (Finset.prod_nonneg fun i _ ↦ abs_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      rw [pow_add]; ring
    refine le_trans ?_ e1
    have e3 : r / 6 / (17 * r) = exp (-log 102) := by
      rw [exp_neg, exp_log (by norm_num)]; field_simp; norm_num
    have e4 : log 102 ≤ 5 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      calc (102 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
        _ = _ := by rw [← exp_nat_mul]; norm_num
    rw [e3, ← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    push_cast
    have e5 : (n + n' : ℝ) * log 102 ≤ 20 * M * 5 :=
      mul_le_mul (by linarith) e4 (log_nonneg (by norm_num)) (by positivity)
    linarith
  have hfin {B P Q : ℝ} {g : ℂ} (h1 : exp (B - 145 * M) * P ≤ ‖g‖) (hP : 0 ≤ P)
      (h2 : exp (-(100 * M)) ≤ P * Q) (hQ : Q ≤ 1) : exp (B - 245 * M) ≤ ‖g‖ := by
    refine le_trans ?_ h1
    rw [show B - 245 * M = (B - 145 * M) + -(100 * M) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_of_le_one_right hP hQ)) (exp_pos _).le
  exact ⟨hfin (hz z hzb) hP0 hPP hP1', hfin (hz' z hzb) hP0' (hPP.trans_eq (mul_comm _ _)) hP1⟩

end MMSE.Bounded
