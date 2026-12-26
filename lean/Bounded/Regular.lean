import Bounded.Zeros
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv

/-! The logarithmic derivative of a function on a disc is the sum of the fractions at its
zeros and a holomorphic remainder of controlled size. -/

noncomputable section
open Set Metric Real ComplexConjugate

namespace MMSE.Bounded

variable {G h F : ℂ → ℂ} {r M M' S : ℝ} {n : ℕ} {p : Fin n → ℂ} {w : ℂ}

/-- Logarithmic derivative of a function without zeros, from an upper bound and
one lower bound. -/
theorem norm_logDeriv_le (hr : 0 < r) (hS : 0 < S) (hF : DifferentiableOn ℂ F (ball 0 (12 * r)))
    (h0 : ∀ z ∈ ball (0 : ℂ) (12 * r), F z ≠ 0) (hw : ‖w‖ ≤ r)
    (hup : ∀ z ∈ ball (0 : ℂ) (12 * r), ‖F z‖ ≤ exp S * ‖F w‖) {z : ℂ} (hz : ‖z‖ < 6 * r) :
    ‖logDeriv F z‖ ≤ 32 / 3 * S / r := by
  have hwb : w ∈ ball (0 : ℂ) (12 * r) := by rw [mem_ball_zero_iff]; linarith
  have hL : DifferentiableOn ℂ (logDeriv F) (ball 0 (12 * r)) :=
    (hF.deriv isOpen_ball).div hF h0
  obtain ⟨φ, hφ⟩ := hL.isExactOn_ball
  have hφd : DifferentiableOn ℂ φ (ball 0 (12 * r)) := fun x hx ↦
    (hφ x hx).differentiableAt.differentiableWithinAt
  -- the function is a constant times the exponential of the primitive
  have hconst : ∀ x ∈ ball (0 : ℂ) (12 * r),
      F x * Complex.exp (-φ x) = F w * Complex.exp (-φ w) := by
    intro x hx
    refine (convex_ball (0 : ℂ) (12 * r)).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun x ↦ F x * Complex.exp (-φ x)) (hF.mul hφd.neg.cexp) (fun y hy ↦ ?_) hx hwb
    have hFy := (hF.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt
    have h1 : HasDerivAt (fun x ↦ F x * Complex.exp (-φ x))
        (deriv F y * Complex.exp (-φ y) + F y * (Complex.exp (-φ y) * -logDeriv F y)) y :=
      hFy.mul (hφ y hy).neg.cexp
    have h2 : deriv F y * Complex.exp (-φ y) + F y * (Complex.exp (-φ y) * -logDeriv F y) = 0 := by
      rw [logDeriv_apply]
      field_simp [h0 y hy]
      ring
    rw [h2] at h1
    rw [h1.hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hy)]
    ext; simp
  have hre : ∀ x ∈ ball (0 : ℂ) (12 * r), (φ x - φ w).re ≤ S := by
    intro x hx
    have h1 : F x = F w * Complex.exp (φ x - φ w) := by
      have h2 := hconst x hx
      have h3 : Complex.exp (-φ x) * Complex.exp (φ x) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      calc F x = F x * Complex.exp (-φ x) * Complex.exp (φ x) := by rw [mul_assoc, h3, mul_one]
        _ = _ := by rw [h2, mul_assoc, ← Complex.exp_add]; congr 2; ring
    have h4 := hup x hx
    rw [h1, norm_mul, Complex.norm_exp, mul_comm] at h4
    exact exp_le_exp.mp (le_of_mul_le_mul_right h4 (norm_pos_iff.mpr (h0 w hwb)))
  -- the primitive is bounded on a smaller disc
  have hbc {x : ℂ} (hx : ‖x - w‖ ≤ 8 * r) : ‖φ x - φ w‖ ≤ 32 / 3 * S := by
    have hsub {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (11 * r)) : w + ζ ∈ ball (0 : ℂ) (12 * r) := by
      rw [mem_ball_zero_iff] at hζ ⊢
      exact (norm_add_le _ _).trans_lt (by linarith)
    have h1 := Complex.borelCaratheodory_zero (f := fun ζ ↦ φ (w + ζ) - φ w) (M := 2 * S)
      (R := 11 * r) (z := x - w) (by linarith)
      ((hφd.comp (by fun_prop) fun ζ hζ ↦ hsub hζ).sub_const _)
      (fun ζ hζ ↦ (hre _ (hsub hζ)).trans_lt (by linarith)) (by positivity)
      (by rw [mem_ball_zero_iff]; linarith) (by simp)
    dsimp only at h1
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (x - w)]
  -- Cauchy's estimate
  have hsub : closedBall z r ⊆ ball (0 : ℂ) (12 * r) := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
      _ < 12 * r := (norm_add_le _ _).trans_lt (by linarith)
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun x ↦ φ x - φ w) hr
    ((hφd.sub_const _).diffContOnCl_ball hsub) (C := 32 / 3 * S) (fun x hx ↦ hbc (by
      rw [mem_sphere, dist_eq_norm] at hx
      calc ‖x - w‖ = ‖(x - z) + z - w‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - z‖ + ‖z‖ + ‖w‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 8 * r := by linarith))
  have hzb : z ∈ ball (0 : ℂ) (12 * r) := by rw [mem_ball_zero_iff]; linarith
  rwa [deriv_sub_const, (hφ z hzb).deriv] at h1

theorem logDeriv_mirrored (hr : 0 < r) {q z : ℂ} (hq : ‖q‖ ≤ 12 * r) (hz : ‖z‖ ≤ 12 * r) :
    mirrored (16 * r) q z ≠ 0 ∧ ‖logDeriv (mirrored (16 * r) q) z‖ ≤ 3 / 28 / r := by
  have hR : ((16 * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 16 * r ≠ 0)
  have h1 : 112 * r ^ 2 ≤ ‖((16 * r : ℝ) : ℂ) ^ 2 - conj q * z‖ := by
    have h2 := norm_sub_norm_le (((16 * r : ℝ) : ℂ) ^ 2) (conj q * z)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
      RCLike.norm_conj] at h2
    have h3 := mul_le_mul hq hz (norm_nonneg _) (by positivity)
    nlinarith
  have hne : ((16 * r : ℝ) : ℂ) ^ 2 - conj q * z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at h1; nlinarith [pow_pos hr 2]
  refine ⟨div_ne_zero hne hR, ?_⟩
  have hd : HasDerivAt (mirrored (16 * r) q) (-conj q / ((16 * r : ℝ) : ℂ)) z := by
    unfold mirrored
    have h4 := (((hasDerivAt_id z).const_mul (conj q)).const_sub
      (((16 * r : ℝ) : ℂ) ^ 2)).div_const ((16 * r : ℝ) : ℂ)
    simpa using h4
  rw [logDeriv_apply, hd.deriv, mirrored, div_div_div_cancel_right₀ hR, norm_div, norm_neg,
    RCLike.norm_conj, div_le_div_iff₀ (norm_pos_iff.mpr hne) hr]
  nlinarith

/-- The zeros in a disc and the size of the remaining factor. -/
theorem local_representation (hr : 0 < r) (hS : 0 < M + M')
    (hG : DifferentiableOn ℂ G (ball 0 (32 * r)))
    (hup : ∀ z ∈ ball (0 : ℂ) (32 * r), ‖G z‖ ≤ exp M) (hw : ‖w‖ ≤ r)
    (hlow : exp (-M') ≤ ‖G w‖) :
    ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), Divided G r p h ∧ (n : ℝ) ≤ 5 * (M + M') ∧
      (∀ z, ‖z‖ ≤ 12 * r → h z ≠ 0) ∧
      ∀ z, ‖z‖ < 6 * r → ‖logDeriv h z‖ ≤ 12 * (M + M') / r := by
  obtain ⟨n, p, h, hd, hn, h0⟩ := exists_divided hr hG hup hw hlow
  refine ⟨n, p, h, hd, hn, h0, fun z hz ↦ ?_⟩
  have hsub : ball (0 : ℂ) (12 * r) ⊆ ball 0 (32 * r) := ball_subset_ball (by linarith)
  have hle {x : ℂ} (hx : x ∈ ball (0 : ℂ) (12 * r)) : ‖x‖ ≤ 12 * r :=
    (mem_ball_zero_iff.mp hx).le
  have hm (x : ℂ) (hx : ‖x‖ ≤ 12 * r) (i : Fin n) := logDeriv_mirrored hr (hd.bound i) hx
  have hzb : z ∈ ball (0 : ℂ) (12 * r) := by rw [mem_ball_zero_iff]; linarith
  have h1 := norm_logDeriv_le (F := lifted r p h) (S := M + M') hr hS (hd.lifted_diff.mono hsub)
    (fun x hx ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hm x (hle hx) i).1)
      (h0 x (hle hx))) hw (fun x hx ↦ by
        have h2 := hd.le_lifted hr hw
        have h3 : 1 ≤ exp ((n : ℝ) * (1 / 5)) := one_le_exp (by positivity)
        calc _ ≤ exp M := hd.lifted_le hr hup (by linarith [hle hx])
          _ = exp (M + M') * exp (-M') := by rw [← exp_add]; congr 1; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (hlow.trans ?_) (exp_pos _).le
              exact (le_mul_of_one_le_left (norm_nonneg _) h3).trans h2) hz
  have hdm (i : Fin n) : DifferentiableAt ℂ (mirrored (16 * r) (p i)) z := by
    unfold mirrored; fun_prop
  have h4 : logDeriv (lifted r p h) z
      = (∑ i, logDeriv (mirrored (16 * r) (p i)) z) + logDeriv h z := by
    unfold lifted
    rw [logDeriv_mul z (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hm z (hle hzb) i).1)
      (h0 z (hle hzb)) (DifferentiableAt.fun_finset_prod fun i _ ↦ hdm i)
      (hd.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hzb))),
      logDeriv_prod (fun i _ ↦ (hm z (hle hzb) i).1) fun i _ ↦ hdm i]
  have h5 : ‖∑ i, logDeriv (mirrored (16 * r) (p i)) z‖ ≤ n * (3 / 28 / r) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hm z (hle hzb) i).2).trans ?_)
    simp
  calc ‖logDeriv h z‖ = ‖logDeriv (lifted r p h) z
        - ∑ i, logDeriv (mirrored (16 * r) (p i)) z‖ := by rw [h4, add_sub_cancel_left]
    _ ≤ 32 / 3 * (M + M') / r + 5 * (M + M') * (3 / 28 / r) :=
        (norm_sub_le _ _).trans (add_le_add h1 (h5.trans (by gcongr)))
    _ = (32 / 3 + 15 / 28) * (M + M') / r := by ring
    _ ≤ _ := by gcongr; norm_num

end MMSE.Bounded
