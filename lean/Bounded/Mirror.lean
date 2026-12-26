import Bounded.Covering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! The factors `(z + conj p) / (z - p)` on the right half plane, and a sum over
separated points. -/

noncomputable section
open Set Real ComplexConjugate

namespace MMSE.Bounded

/-- A factor of modulus one on the imaginary axis, with a pole at `p`. -/
def mirror (p z : ℂ) : ℂ := (z + conj p) / (z - p)

/-- A bound for the logarithm of the modulus of `mirror p z`. -/
def gain (p z : ℂ) : ℝ := 2 * z.re * p.re / Complex.normSq (z - p)

theorem norm_mirror_sq {p z : ℂ} (h : z ≠ p) : ‖mirror p z‖ ^ 2 = 1 + 2 * gain p z := by
  have hn : 0 < Complex.normSq (z - p) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  have e : (1 + 2 * gain p z) * Complex.normSq (z - p)
      = Complex.normSq (z - p) + 4 * z.re * p.re := by
    unfold gain; field_simp; ring
  rw [mirror, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, div_eq_iff hn.ne', e]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem norm_mirror_le {p z : ℂ} (h : z ≠ p) : ‖mirror p z‖ ≤ exp (gain p z) := by
  refine (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp ?_
  rw [norm_mirror_sq h, ← exp_nat_mul]
  push_cast
  linarith [add_one_le_exp (2 * gain p z)]

/-- Lower bound at a far point of the real axis. -/
theorem le_norm_mirror {p : ℂ} {X : ℝ} (hX : 0 < X) (hp : 0 < p.re) (hpX : p.re ≤ X / 20)
    (hy : |p.im| ≤ X / 20) : exp (13 / 4 * (p.re / X)) ≤ ‖mirror p ((X / 2 : ℝ) : ℂ)‖ := by
  set z : ℂ := ((X / 2 : ℝ) : ℂ) with hz
  have hzr : z.re = X / 2 := Complex.ofReal_re _
  have hzi : z.im = 0 := Complex.ofReal_im _
  have hne : z ≠ p := fun h ↦ by rw [← h, hzr] at hpX; linarith
  have hn : 0 < Complex.normSq (z - p) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  refine (sq_le_sq₀ (exp_pos _).le (norm_nonneg _)).mp ?_
  rw [norm_mirror_sq hne, ← exp_nat_mul]
  set N := Complex.normSq (z - p) with hN
  have hNe : N = (X / 2 - p.re) ^ 2 + p.im ^ 2 := by
    rw [hN, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hzr, hzi]; ring
  have hy2 : p.im ^ 2 ≤ (X / 20) ^ 2 := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have hN' : N + 2 * X * p.re ≤ 4 / 13 * X ^ 2 := by rw [hNe]; nlinarith
  set c := 13 / 4 * (p.re / X) with hc
  have h1 : 2 * c * (N + 2 * X * p.re) ≤ 2 * X * p.re := by
    calc 2 * c * (N + 2 * X * p.re) ≤ 2 * c * (4 / 13 * X ^ 2) :=
          mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = 2 * X * p.re := by rw [hc]; field_simp
  have h2 : N ≤ exp (-(2 * c)) * (N + 2 * X * p.re) := by
    have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2 * c)))
      (by positivity : 0 ≤ N + 2 * X * p.re)
    linarith
  have h4 : exp (2 * c) * N ≤ N + 2 * X * p.re := by
    have h5 : exp (2 * c) * exp (-(2 * c)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc exp (2 * c) * N ≤ exp (2 * c) * (exp (-(2 * c)) * (N + 2 * X * p.re)) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = exp (2 * c) * exp (-(2 * c)) * (N + 2 * X * p.re) := by ring
      _ = _ := by rw [h5, one_mul]
  have e : 1 + 2 * gain p z = (N + 2 * X * p.re) / N := by
    unfold gain; rw [hzr, ← hN]; field_simp
  rw [e, le_div_iff₀ hn]
  exact_mod_cast h4

variable {ι : Type*}

/-- Interaction of one interval with all the others in a disjoint family. -/
theorem sum_separated [DecidableEq ι] (s : Finset ι) {y r : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j < |y i - y j|) {k : ι} (hk : k ∈ s) :
    ∑ j ∈ s.erase k, r k * r j / (y j - y k) ^ 2 ≤ 8 := by
  have hrk := hr k hk
  let W : ℝ → ℝ := fun x ↦ arctan ((x - y k) / r k)
  have hd (x : ℝ) : HasDerivAt W (1 / (1 + ((x - y k) / r k) ^ 2) * (1 / r k)) x :=
    (((hasDerivAt_id x).sub_const (y k)).div_const (r k)).arctan
  have hmono : Monotone W := fun a b hab ↦ arctan_strictMono.monotone
    (div_le_div_of_nonneg_right (by linarith) hrk.le)
  have hterm (j : ι) (hj : j ∈ s.erase k) : r k * r j / (y j - y k) ^ 2
      ≤ 5 / 2 * (W (y j + r j) - W (y j - r j)) := by
    obtain ⟨hjk, hjs⟩ := Finset.mem_erase.mp hj
    have hrj := hr j hjs
    have hs := hsep j hjs k hk hjk
    set Δ := |y j - y k| with hΔ
    have hΔ0 : 0 < Δ := by linarith
    have hsq : (y j - y k) ^ 2 = Δ ^ 2 := (sq_abs _).symm
    have hmv := (convex_Icc (y j - r j) (y j + r j)).mul_sub_le_image_sub_of_le_deriv
      (f := W) (C := r k / (5 * Δ ^ 2)) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        have hx1 : |x - y k| ≤ 2 * Δ := by
          have h1 : |x - y j| ≤ r j := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          calc |x - y k| = |(x - y j) + (y j - y k)| := by congr 1; ring
            _ ≤ r j + Δ := (abs_add_le _ _).trans (add_le_add h1 le_rfl)
            _ ≤ 2 * Δ := by linarith
        have hx2 : (x - y k) ^ 2 ≤ 4 * Δ ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (x - y k)]
        have e : 1 / (1 + ((x - y k) / r k) ^ 2) * (1 / r k)
            = r k / (r k ^ 2 + (x - y k) ^ 2) := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_left hrk.le (by positivity) (by nlinarith))
      (y j - r j) ⟨le_rfl, by linarith⟩ (y j + r j) ⟨by linarith, le_rfl⟩ (by linarith)
    rw [hsq]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmv (by norm_num))
    field_simp
    ring
  have hinc := sum_increment_le (s.erase k) (a := fun j ↦ y j - r j) (b := fun j ↦ y j + r j)
    (m := -(π / 2)) (M := π / 2) hmono (fun t ↦ (neg_pi_div_two_lt_arctan _).le)
    (fun t ↦ (arctan_lt_pi_div_two _).le)
    (fun j hj ↦ by linarith [hr j (Finset.mem_of_mem_erase hj)])
    (fun i hi j hj hij ↦ by
      have hs := hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      refine Set.disjoint_left.mpr fun x hx hx' ↦ absurd hs (not_lt.mpr ?_)
      exact abs_le.mpr ⟨by linarith [hx.1, hx.2, hx'.1, hx'.2],
        by linarith [hx.1, hx.2, hx'.1, hx'.2]⟩)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  linarith [pi_lt_d2]

end MMSE.Bounded
