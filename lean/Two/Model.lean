import Two.Local
import Two.Double

/-! The normalized second derivative near a late time is close to a fixed function. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The derivative of `exp (δ s) sinh (k s) / k`. -/
def model (δ k : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (δ * s) * (δ * (Complex.sinh (k * s) / k) + Complex.cosh (k * s))

theorem model_conj (δ k : ℝ) (s : ℂ) : conj (model δ k s) = model δ k (conj s) := by
  simp only [model, map_mul, map_add, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj,
    ← Complex.sinh_conj, ← Complex.cosh_conj]

theorem norm_sinh_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖Complex.sinh x‖ ≤ 2 * ‖x‖ := by
  have h1 := Complex.norm_exp_sub_one_le hx
  have h2 := Complex.norm_exp_sub_one_le (x := -x) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have e1 : Complex.sinh x = ((Complex.exp x - 1) - (Complex.exp (-x) - 1)) / 2 := by
    rw [Complex.sinh]; ring
  rw [e1, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The common radius. -/
def radius (K : ℝ) : ℝ := 1 / (256 * (1 + 2 * K))

variable {K δ k : ℝ} {s : ℂ}

theorem radius_pos (hK : 0 < K) : 0 < radius K := by rw [radius]; positivity

theorem radius_mul (hK : 0 < K) : (1 + 2 * K) * radius K = 1 / 256 := by
  rw [radius]; field_simp

/-- Sizes on the common disc. -/
theorem disc_sizes (hK : 0 < K) (hδ : |δ| ≤ 1) (hk : 0 < k) (hk2 : k ≤ 2 * K)
    (hs : s ∈ ball (0 : ℂ) (radius K)) : ‖s‖ ≤ 1 / 256 ∧ ‖(k : ℂ) * s‖ ≤ 1 / 256 ∧
      ‖(δ : ℂ) * s‖ ≤ 1 / 256 ∧ ‖Complex.sinh (k * s) / k‖ ≤ 1 / 128 := by
  have h0 := (mem_ball_zero_iff.mp hs).le
  have h1 := radius_mul hK
  have hr := radius_pos hK
  have a1 : ‖s‖ ≤ 1 / 256 := by nlinarith
  have a2 : ‖(k : ℂ) * s‖ ≤ 1 / 256 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    nlinarith [mul_le_mul hk2 h0 (norm_nonneg s) (by positivity)]
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg s, abs_nonneg δ]
  · have h2 := norm_sinh_le (a2.trans (by norm_num))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, div_le_iff₀ hk]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le] at h2
    nlinarith

theorem model_near (hK : 0 < K) (hδ : |δ| ≤ 1) (hk : 0 < k) (hk2 : k ≤ 2 * K)
    (hs : s ∈ ball (0 : ℂ) (radius K)) : ‖model δ k s - 1‖ ≤ 1 / 32 := by
  obtain ⟨-, a2, a3, a4⟩ := disc_sizes hK hδ hk hk2 hs
  have b1 := Complex.norm_exp_sub_one_le (a3.trans (by norm_num))
  have b2 := norm_cosh_sub_one_le (a2.trans (by norm_num))
  set S := Complex.sinh (k * s) / k
  set X := Complex.exp (δ * s) - 1 with hX
  set Y := Complex.cosh (k * s) - 1 with hY
  have b3 : ‖(δ : ℂ) * S‖ ≤ 1 / 128 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg S, abs_nonneg δ]
  have e : model δ k s - 1 = X * (δ * S + Y) + (δ * S + Y) + X := by rw [model, hX, hY]; ring
  have b4 : ‖(δ : ℂ) * S + Y‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith)
  have b5 : ‖X‖ ≤ 1 / 128 := by linarith
  have b6 : ‖X * (δ * S + Y)‖ ≤ 1 / 128 * (1 / 64) := by
    rw [norm_mul]; exact mul_le_mul b5 b4 (norm_nonneg _) (by norm_num)
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith

theorem model_unit (hK : 0 < K) (hδ : |δ| ≤ 1) (hk : 0 < k) (hk2 : k ≤ 2 * K) :
    Unit (model δ k) (radius K) := by
  refine ⟨?_, fun s hs ↦ (model_near hK hδ hk hk2 hs).trans (by norm_num)⟩
  unfold model
  fun_prop

/-- A quotient of nearby quantities. -/
theorem ratio_close {e e₀ m m₀ A A₀ B B₀ β : ℂ} {η : ℝ} (hη : η ≤ 1 / 2) (h1 : ‖e - e₀‖ ≤ η)
    (h2 : ‖m - m₀‖ ≤ η) (h3 : ‖A - 2 * A₀‖ ≤ η) (h4 : ‖B - 2 * B₀‖ ≤ η) (h5 : ‖β - 2‖ ≤ η)
    (e1 : ‖e₀‖ ≤ 1) (m1 : ‖m₀‖ ≤ 1) (a1 : ‖A₀‖ ≤ 1) (b1 : ‖B₀‖ ≤ 2) :
    ‖Complex.exp e * (m * A + B) / β - Complex.exp e₀ * (m₀ * A₀ + B₀)‖ ≤ 64 * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h1
  have e2 : ‖e‖ ≤ 2 := by linarith [norm_le_norm_add_norm_sub' e e₀]
  have m2 : ‖m‖ ≤ 3 / 2 := by linarith [norm_le_norm_add_norm_sub' m m₀]
  have x2 : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have x1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have c1 : ‖Complex.exp e‖ ≤ 8 := (Complex.norm_exp_le_exp_norm e).trans
    ((Real.exp_le_exp.mpr e2).trans x2)
  have c2 : ‖Complex.exp e₀‖ ≤ 3 := (Complex.norm_exp_le_exp_norm e₀).trans
    ((Real.exp_le_exp.mpr e1).trans x1)
  have c3 : ‖Complex.exp e - Complex.exp e₀‖ ≤ 8 * η :=
    (norm_exp_sub_exp_le e2 (e1.trans (by norm_num))).trans
      (mul_le_mul x2 h1 (norm_nonneg _) (by norm_num))
  have hβ : 3 / 2 ≤ ‖β‖ := by
    have h6 := norm_le_norm_add_norm_sub β 2
    rw [Complex.norm_ofNat] at h6
    linarith
  have hβ0 : β ≠ 0 := norm_pos_iff.mp (by linarith)
  set N₀ := 2 * (m₀ * A₀ + B₀) with hN₀
  have n0 : ‖N₀‖ ≤ 6 := by
    rw [hN₀, norm_mul, Complex.norm_ofNat]
    have h6 : ‖m₀ * A₀‖ ≤ 1 * 1 := by
      rw [norm_mul]; exact mul_le_mul m1 a1 (norm_nonneg _) zero_le_one
    linarith [norm_add_le (m₀ * A₀) B₀]
  have n1 : ‖m * A + B - N₀‖ ≤ 9 / 2 * η := by
    have e3 : m * A + B - N₀ = m * (A - 2 * A₀) + (m - m₀) * (2 * A₀) + (B - 2 * B₀) := by
      rw [hN₀]; ring
    have h6 : ‖m * (A - 2 * A₀)‖ ≤ 3 / 2 * η := by
      rw [norm_mul]; exact mul_le_mul m2 h3 (norm_nonneg _) (by norm_num)
    have h7 : ‖(m - m₀) * (2 * A₀)‖ ≤ η * (2 * 1) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul h2 (by linarith) (by positivity) hη0
    rw [e3]
    refine (norm_add₃_le).trans ?_
    linarith
  have e4 : Complex.exp e * (m * A + B) / β - Complex.exp e₀ * (m₀ * A₀ + B₀) =
      (Complex.exp e * (2 * (m * A + B - N₀)) + (Complex.exp e - Complex.exp e₀) * (2 * N₀) -
        (β - 2) * (Complex.exp e₀ * N₀)) / (2 * β) := by
    rw [hN₀]; field_simp; ring
  rw [e4, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
  have i1 : ‖Complex.exp e * (2 * (m * A + B - N₀))‖ ≤ 8 * (2 * (9 / 2 * η)) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul c1 (by linarith) (by positivity) (by norm_num)
  have i2 : ‖(Complex.exp e - Complex.exp e₀) * (2 * N₀)‖ ≤ 8 * η * (2 * 6) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul c3 (by linarith) (by positivity) (by positivity)
  have i3 : ‖(β - 2) * (Complex.exp e₀ * N₀)‖ ≤ η * (3 * 6) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul h5 (mul_le_mul c2 n0 (norm_nonneg _) (by norm_num)) (by positivity) hη0
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  nlinarith

variable {P : Measure ℝ} [IsProbabilityMeasure P] {a a' : ℝ → ℝ} {z : ℝ → ℂ} {j : ℤ} {C₀ T₀ : ℝ}

/-- The normalized second derivative in the coordinates of a late time. -/
def shape (P : Measure ℝ) (a : ℝ → ℝ) (j : ℤ) (T : ℝ) (ω : ℂ → ℂ) (t s : ℂ) : ℂ :=
  Complex.exp (((line P a j T t + ω t) * s + s ^ 2 / 2) / (T + t) +
      middle (posHalf P) (negHalf P) a T * s) *
    (((line P a j T t + ω t + s) / (T + t) + middle (posHalf P) (negHalf P) a T) *
        frame (posHalf P) (negHalf P) a T t
          ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I + ω t + s) +
      deriv (frame (posHalf P) (negHalf P) a T t)
        ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I + ω t + s)) /
    deriv (frame (posHalf P) (negHalf P) a T t)
      ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I + ω t)

/-- At real times the function `shape` is the normalized second derivative. -/
theorem shape_real (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a') {T : ℝ}
    (hT : 0 < T) {ω : ℂ → ℂ} {t : ℝ} (hT' : 0 < T + t)
    (hz : line P a j T t + ω t = z (T + t))
    (h0 : frame (posHalf P) (negHalf P) a T t
      ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I + ω t) = 0)
    (h1 : deriv (frame (posHalf P) (negHalf P) a T t)
      ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I + ω t) ≠ 0)
    (hz0 : heat P (T + t) (z (T + t)) = 0) :
    weight P (T + t) (z (T + t)) ≠ 0 ∧ curv P (T + t) (z (T + t)) = shape P a j T ω t := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  set p := posHalf P with hp
  set n := negHalf P with hn
  set k := halfGap p n a T with hk
  set d := middle p n a T with hd
  set u : ℂ := (height j / k : ℝ) * Complex.I + ω t with hu
  set ζ := z (T + t) with hζ
  have hζu : ζ = a T - d * t + u := by rw [← hz, line, hu]; ring
  have hτ : ((T + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT'.ne'
  have hds : Differentiable ℂ (frame p n a T t) :=
    differentiableOn_univ.mp ((h.heat_frame T).joint.space t (mem_univ _))
  set c : ℝ := (k ^ 2 - d ^ 2) / 2 with hc
  set M : ℂ := Complex.exp (ζ ^ 2 / (2 * (T + t : ℝ))) * (mom p a 0 T * Complex.exp (d * u + t * c))
    with hM
  have hM0 : M ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (by exact_mod_cast (mom_zero_pos h.abs_right a T).ne') (Complex.exp_ne_zero _))
  have hb : bell P (T + t) ζ = fun s ↦ M * (Complex.exp ((ζ * s + s ^ 2 / 2) / (T + t) + d * s) *
      frame p n a T t (u + s)) := by
    funext s
    have e1 := h.cheat_frame hT t (u + s)
    rw [cheat_halves hP] at e1
    have e2 : heat P (T + t) (ζ + s) = mom p a 0 T * Complex.exp (d * (u + s) + t * c) *
        frame p n a T t (u + s) := by
      rw [← cheat_ofReal, hζu, add_assoc]
      push_cast
      exact e1
    have e3 : (ζ + s) ^ 2 / (2 * ((T + t : ℝ) : ℂ)) = ζ ^ 2 / (2 * ((T + t : ℝ) : ℂ)) +
        (ζ * s + s ^ 2 / 2) / ((T + t : ℝ) : ℂ) := by field_simp; ring
    have e4 : d * (u + s) + t * c = (d * u + t * c) + d * s := by ring
    rw [bell, e2, e3, e4, hM]
    push_cast
    simp only [Complex.exp_add]
    ring
  have hd' (s : ℂ) : deriv (bell P (T + t) ζ) s = M * (Complex.exp ((ζ * s + s ^ 2 / 2) / (T + t) +
      d * s) * (((ζ + s) / (T + t) + d) * frame p n a T t (u + s) +
        deriv (frame p n a T t) (u + s))) := by
    rw [hb]
    have g1 : HasDerivAt (fun s ↦ (ζ * s + s ^ 2 / 2) / (T + t) + d * s) ((ζ + s) / (T + t) + d) s := by
      have g2 := (((((hasDerivAt_id s).const_mul ζ).add (((hasDerivAt_id s).pow 2).div_const 2)
        ).div_const (T + t : ℂ))).add ((hasDerivAt_id s).const_mul (d : ℂ))
      refine g2.congr_deriv ?_
      simp only [id]
      push_cast
      ring
    have g3 : HasDerivAt (fun s ↦ frame p n a T t (u + s)) (deriv (frame p n a T t) (u + s)) s := by
      simpa using (hds (u + s)).hasDerivAt.comp_of_eq s ((hasDerivAt_id s).const_add u) rfl
    refine (((g1.cexp.mul g3).const_mul M).congr_deriv ?_).deriv
    ring
  have hW : weight P (T + t) ζ = M * deriv (frame p n a T t) u := by
    rw [← bell_weight (Symm.compact_of_bound hP.bound) hz0, hd' 0]
    simp only [add_zero, mul_zero, h0, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, Complex.exp_zero, one_mul]
  refine ⟨by rw [hW]; exact mul_ne_zero hM0 h1, ?_⟩
  funext s
  rw [curv, hd', hW, mul_div_mul_left _ _ hM0, shape, hz]

end MMSE.Two
