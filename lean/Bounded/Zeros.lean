import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A function on a disc as a product over its zeros in a smaller disc and a factor
without zeros there. The number of zeros is bounded by the size of the function and one
lower bound, using the maximum principle. -/

noncomputable section
open Set Metric Real ComplexConjugate

namespace MMSE.Bounded

variable {G h : ℂ → ℂ} {r M M' : ℝ} {n : ℕ} {p : Fin n → ℂ} {w : ℂ}

/-- The factor that replaces `z - p` inside the circle of radius `R`. -/
def mirrored (R : ℝ) (p z : ℂ) : ℂ := (R ^ 2 - conj p * z) / R

theorem norm_mirrored_sq {R : ℝ} (hR : 0 < R) (p z : ℂ) :
    ‖mirrored R p z‖ ^ 2 =
      ‖z - p‖ ^ 2 + (R ^ 2 - ‖p‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / R ^ 2 := by
  have hR' : ‖(R : ℂ)‖ ^ 2 = R ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e : ‖(R : ℂ) ^ 2 - conj p * z‖ ^ 2
      = R ^ 2 * ‖z - p‖ ^ 2 + (R ^ 2 - ‖p‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [mirrored, norm_div, div_pow, hR', e]
  field_simp

/-- A finite list of zeros has been divided out of `G`. -/
structure Divided (G : ℂ → ℂ) (r : ℝ) {n : ℕ} (p : Fin n → ℂ) (h : ℂ → ℂ) : Prop where
  bound : ∀ i, ‖p i‖ ≤ 12 * r
  diff : DifferentiableOn ℂ h (ball 0 (32 * r))
  eq : ∀ z ∈ ball (0 : ℂ) (32 * r), G z = (∏ i, (z - p i)) * h z

/-- The function with each zero reflected in the circle of radius `16 r`. -/
def lifted (r : ℝ) {n : ℕ} (p : Fin n → ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∏ i, mirrored (16 * r) (p i) z) * h z

theorem Divided.lifted_diff (hd : Divided G r p h) :
    DifferentiableOn ℂ (lifted r p h) (ball 0 (32 * r)) := by
  refine DifferentiableOn.mul ?_ hd.diff
  refine DifferentiableOn.fun_finset_prod fun i _ ↦ ?_
  unfold mirrored
  fun_prop

theorem Divided.lifted_le (hd : Divided G r p h) (hr : 0 < r)
    (hup : ∀ z ∈ ball (0 : ℂ) (32 * r), ‖G z‖ ≤ exp M) {z : ℂ} (hz : ‖z‖ ≤ 16 * r) :
    ‖lifted r p h z‖ ≤ exp M := by
  have hsub : closedBall (0 : ℂ) (16 * r) ⊆ ball 0 (32 * r) :=
    closedBall_subset_ball (by linarith)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := 16 * r))
    (hd.lifted_diff.diffContOnCl_ball hsub) (fun ζ hζ ↦ ?_) ?_
  · rw [frontier_ball _ (by positivity), mem_sphere_zero_iff_norm] at hζ
    have hζ' : ζ ∈ ball (0 : ℂ) (32 * r) := hsub (by rw [mem_closedBall_zero_iff, hζ])
    refine (le_of_eq ?_).trans (hup ζ hζ')
    rw [hd.eq ζ hζ', lifted, norm_mul, norm_mul, norm_prod, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_mirrored_sq (by positivity), hζ]
    simp
  · rw [closure_ball _ (by positivity), mem_closedBall_zero_iff]
    exact hz

theorem Divided.le_lifted (hd : Divided G r p h) (hr : 0 < r) (hw : ‖w‖ ≤ r) :
    exp (n * (1 / 5)) * ‖G w‖ ≤ ‖lifted r p h w‖ := by
  have hw' : w ∈ ball (0 : ℂ) (32 * r) := by rw [mem_ball_zero_iff]; linarith
  have he : exp (1 / 5) ≤ 5 / 4 := by
    have h1 := add_one_le_exp (-(1 / 5) : ℝ)
    have h2 : exp (1 / 5) * exp (-(1 / 5)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos (1 / 5 : ℝ)]
  have hterm (i : Fin n) : exp (1 / 5) * ‖w - p i‖ ≤ ‖mirrored (16 * r) (p i) w‖ := by
    have hp := hd.bound i
    have h1 : ‖w - p i‖ ≤ 13 * r := (norm_sub_le _ _).trans (by linarith)
    have h2 : 111 * r ^ 2 ≤
        ((16 * r) ^ 2 - ‖p i‖ ^ 2) * ((16 * r) ^ 2 - ‖w‖ ^ 2) / (16 * r) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 112 * r ^ 2 ≤ (16 * r) ^ 2 - ‖p i‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hp 2]
      have h4 : 255 * r ^ 2 ≤ (16 * r) ^ 2 - ‖w‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]
      refine le_trans ?_ (mul_le_mul h3 h4 (by positivity) (by nlinarith [sq_nonneg r]))
      nlinarith [sq_nonneg (r ^ 2)]
    refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [norm_mirrored_sq (by positivity), mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  rw [hd.eq w hw', lifted, norm_mul, norm_mul, norm_prod, norm_prod, exp_nat_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc exp (1 / 5) ^ n * ∏ i, ‖w - p i‖ = ∏ i, exp (1 / 5) * ‖w - p i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ hterm i

/-- The number of zeros that can be divided out. -/
theorem Divided.card_le (hd : Divided G r p h) (hr : 0 < r)
    (hup : ∀ z ∈ ball (0 : ℂ) (32 * r), ‖G z‖ ≤ exp M) (hw : ‖w‖ ≤ r)
    (hlow : exp (-M') ≤ ‖G w‖) : (n : ℝ) ≤ 5 * (M + M') := by
  have h1 := (mul_le_mul_of_nonneg_left hlow (exp_pos (n * (1 / 5))).le).trans
    ((hd.le_lifted hr hw).trans (hd.lifted_le hr hup (by linarith)))
  rw [← exp_add, exp_le_exp] at h1
  linarith

/-- All the zeros in the disc of radius `12 r` can be divided out. -/
theorem exists_divided (hr : 0 < r) (hG : DifferentiableOn ℂ G (ball 0 (32 * r)))
    (hup : ∀ z ∈ ball (0 : ℂ) (32 * r), ‖G z‖ ≤ exp M) (hw : ‖w‖ ≤ r)
    (hlow : exp (-M') ≤ ‖G w‖) :
    ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), Divided G r p h ∧ (n : ℝ) ≤ 5 * (M + M') ∧
      ∀ z, ‖z‖ ≤ 12 * r → h z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hall (n : ℕ) : ∃ (p : Fin n → ℂ) (h : ℂ → ℂ), Divided G r p h := by
    induction n with
    | zero => exact ⟨Fin.elim0, G, fun i ↦ i.elim0, hG, fun z _ ↦ by simp⟩
    | succ n ih =>
      obtain ⟨p, h, hd⟩ := ih
      obtain ⟨q, hq, hq0⟩ := hcon n p h hd (hd.card_le hr hup hw hlow)
      have hmem : ball (0 : ℂ) (32 * r) ∈ nhds q :=
        isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)
      refine ⟨Fin.cons q p, dslope h q, fun i ↦ ?_,
        (Complex.differentiableOn_dslope hmem).mpr hd.diff, fun z hz ↦ ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using hq
        · simpa using hd.bound j
      · have h1 := sub_smul_dslope h q z
        rw [hq0, sub_zero, smul_eq_mul] at h1
        rw [hd.eq z hz, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← h1]
        ring
  obtain ⟨m, hm⟩ := exists_nat_gt (5 * (M + M'))
  obtain ⟨p, h, hd⟩ := hall m
  exact absurd (hd.card_le hr hup hw hlow) (not_le.mpr hm)

end MMSE.Bounded
