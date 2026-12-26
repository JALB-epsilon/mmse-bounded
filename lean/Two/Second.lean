import Two.Slow

/-! The zeros of a law to second order in the variances, uniformly for complex times near a late
time. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The exponential to third order. -/
theorem exp_third {p t D : ℂ} {M L : ℝ} (hM : 0 ≤ M) (hp : ‖p‖ ≤ M) (ht : ‖t‖ ≤ 1) (hD : ‖D‖ ≤ L) :
    ‖Complex.exp (p * D + t * D ^ 2 / 2) - 1 - p * D - (p ^ 2 + t) / 2 * D ^ 2‖ ≤
      ((M + L) ^ 3 * Real.exp ((M + L) * L) + M + L) * ‖D‖ ^ 3 := by
  have hL : 0 ≤ L := (norm_nonneg D).trans hD
  have hD0 := norm_nonneg D
  set w := p * D + t * D ^ 2 / 2 with hw
  have hwn : ‖w‖ ≤ (M + L) * ‖D‖ := by
    have h1 : ‖p * D‖ ≤ M * ‖D‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp hD0
    have h2 : ‖t * D ^ 2 / 2‖ ≤ L * ‖D‖ := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
      have h3 : ‖t‖ * ‖D‖ ^ 2 ≤ 1 * ‖D‖ ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      nlinarith
    exact (norm_add_le _ _).trans (by linarith)
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : ‖w‖ ^ 3 * Real.exp ‖w‖ ≤ ((M + L) * ‖D‖) ^ 3 * Real.exp ((M + L) * L) := by
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwn 3) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    exact hwn.trans (mul_le_mul_of_nonneg_left hD (by positivity))
  have e : Complex.exp w - 1 - p * D - (p ^ 2 + t) / 2 * D ^ 2 =
      (Complex.exp w - (0 + w ^ 0 / ((1 : ℕ) : ℂ) + w ^ 1 / (((0 + 1) * 1 : ℕ) : ℂ) +
        w ^ 2 / (((1 + 1) * ((0 + 1) * 1) : ℕ) : ℂ))) + (p * t / 2 + t ^ 2 / 8 * D) * D ^ 3 := by
    rw [hw]; push_cast; ring
  have h3 : ‖(p * t / 2 + t ^ 2 / 8 * D) * D ^ 3‖ ≤ (M + L) * ‖D‖ ^ 3 := by
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [norm_div, norm_mul, Complex.norm_ofNat]
      have := mul_le_mul hp ht (norm_nonneg _) hM
      linarith
    · rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
      have h4 : ‖t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ht
      have h5 := mul_le_mul (show ‖t‖ ^ 2 / 8 ≤ 1 by linarith) hD hD0 zero_le_one
      linarith
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (h1.trans h2) h3).trans (le_of_eq ?_))
  ring

section half
variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {K : ℝ}

/-- **A half law to second order.** -/
theorem half_expand (hK0 : 0 ≤ K) (hK : ∀ᵐ x ∂μ, |x| ≤ K) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C, 0 ≤ C ∧ ∀ (α : ℝ → ℝ) (T : ℝ) (t s : ℂ), ‖t‖ ≤ 1 → ‖s‖ ≤ U → ∃ r : ℂ,
      ‖r‖ ≤ C * third μ α T ∧ cheat μ (T + t) (α T + s) = mom μ α 0 T *
        Complex.exp (t * mean μ α T ^ 2 / 2 + s * mean μ α T) *
          (1 + ((t * mean μ α T + s) ^ 2 + t) / 2 * var μ α T + r) := by
  set M := K + U with hM
  set C := (M + 2 * K) ^ 3 * Real.exp ((M + 2 * K) * (2 * K)) + M + 2 * K with hC
  refine ⟨C, by positivity, fun α T t s ht hs ↦ ?_⟩
  have h0 := mom_zero_pos hK α T
  have h0C : (mom μ α 0 T : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hm := abs_mean_le hK α T
  set m := mean μ α T with hmd
  set p : ℂ := t * m + s with hp
  have hpM : ‖p‖ ≤ M := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hs)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul ht hm (abs_nonneg _) zero_le_one).trans (one_mul K).le
  let D : ℝ → ℂ := fun x ↦ ((x - m : ℝ) : ℂ)
  let W : ℝ → ℂ := fun x ↦ (Real.exp (psi α T x) : ℂ)
  let g : ℝ → ℂ := fun x ↦ Complex.exp (p * D x + t * D x ^ 2 / 2) - 1 - p * D x -
    (p ^ 2 + t) / 2 * D x ^ 2
  have hψ := continuous_psi α T
  have hDc : Continuous D := by fun_prop
  have hWc : Continuous W := by fun_prop
  have hgc : Continuous g := by fun_prop
  have ic {f : ℝ → ℂ} (hf : Continuous f) : Integrable f μ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable B (hK.mono fun x hx ↦ hB x (abs_le.mp hx))
  -- the moments
  have c0 : ∫ x, W x ∂μ = mom μ α 0 T := by
    rw [mom_zero]; exact integral_ofReal
  have c1 : ∫ x, D x * W x ∂μ = 0 := by
    have h1 := integral_centered hK α T 1 0
    simp only [one_mul, zero_mul, add_zero] at h1
    have h2 := (div_eq_zero_iff.mp h1).resolve_right h0.ne'
    have h3 : (fun x ↦ D x * W x) = fun x ↦ (((x - m) * Real.exp (psi α T x) : ℝ) : ℂ) := by
      funext x; simp only [D, W]; push_cast; ring
    have h4 : ∫ x, (((x - m) * Real.exp (psi α T x) : ℝ) : ℂ) ∂μ =
        ((∫ x, (x - m) * Real.exp (psi α T x) ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h3, h4, h2, Complex.ofReal_zero]
  have c2 : ∫ x, D x ^ 2 * W x ∂μ = var μ α T * mom μ α 0 T := by
    have h1 := integral_centered hK α T 0 1
    simp only [one_mul, zero_mul, zero_add] at h1
    have h2 := (div_eq_iff h0.ne').mp h1
    have h3 : (fun x ↦ D x ^ 2 * W x) = fun x ↦ (((x - m) ^ 2 * Real.exp (psi α T x) : ℝ) : ℂ) := by
      funext x; simp only [D, W]; push_cast; ring
    have h4 : ∫ x, (((x - m) ^ 2 * Real.exp (psi α T x) : ℝ) : ℂ) ∂μ =
        ((∫ x, (x - m) ^ 2 * Real.exp (psi α T x) ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h3, h4, h2]
    push_cast; ring
  -- the remainder
  set R := ∫ x, g x * W x ∂μ with hR
  have hRn : ‖R‖ ≤ C * (∫ x, |x - m| ^ 3 * Real.exp (psi α T x) ∂μ) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_cont hK (by fun_prop :
      Continuous fun x ↦ |x - m| ^ 3 * Real.exp (psi α T x))).const_mul C) ?_
    filter_upwards [hK] with x hx
    have h1 : ‖D x‖ = |x - m| := by simp only [D]; rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖D x‖ ≤ 2 * K := by
      rw [h1]
      rw [abs_le] at hx hm ⊢
      constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]
    have h3 := exp_third (by positivity : 0 ≤ M) hpM ht h2
    have h4 : ‖W x‖ = Real.exp (psi α T x) := by
      simp only [W]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_mul, h4, ← mul_assoc, ← h1]
    exact mul_le_mul_of_nonneg_right (h3.trans (le_of_eq (by rw [hC]))) (Real.exp_pos _).le
  refine ⟨R / mom μ α 0 T, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, third, ← hmd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hRn h0.le
  · set E := Complex.exp (t * m ^ 2 / 2 + s * m) with hE
    have e1 : cheat μ (T + t) (α T + s) = ∫ x, E * (W x + p * (D x * W x) +
        (p ^ 2 + t) / 2 * (D x ^ 2 * W x) + g x * W x) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have e2 : ((T : ℂ) + t) * ((0 * x + x ^ 2 / 2 : ℝ) : ℂ) + (α T + s) * (x : ℂ) =
          (t * m ^ 2 / 2 + s * m) + (p * D x + t * D x ^ 2 / 2) + (psi α T x : ℂ) := by
        simp only [D, psi, hp]; push_cast; ring
      beta_reduce
      rw [one_mul, e2, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
      simp only [g, W]
      ring
    have i1 := ic hWc
    have i2 := (ic (hDc.mul hWc)).const_mul p
    have i3 := (ic ((hDc.pow 2).mul hWc)).const_mul ((p ^ 2 + t) / 2)
    have i4 := ic (hgc.mul hWc)
    have s1 : ∫ x, (W x + p * (D x * W x) + (p ^ 2 + t) / 2 * (D x ^ 2 * W x) + g x * W x) ∂μ =
        mom μ α 0 T + p * 0 + (p ^ 2 + t) / 2 * (var μ α T * mom μ α 0 T) + R := by
      have a1 : ∫ x, (W x + p * (D x * W x) + (p ^ 2 + t) / 2 * (D x ^ 2 * W x) + g x * W x) ∂μ =
          (∫ x, (W x + p * (D x * W x) + (p ^ 2 + t) / 2 * (D x ^ 2 * W x)) ∂μ) + R :=
        integral_add ((i1.add i2).add i3) i4
      have a2 : ∫ x, (W x + p * (D x * W x) + (p ^ 2 + t) / 2 * (D x ^ 2 * W x)) ∂μ =
          (∫ x, (W x + p * (D x * W x)) ∂μ) + ∫ x, (p ^ 2 + t) / 2 * (D x ^ 2 * W x) ∂μ :=
        integral_add (i1.add i2) i3
      have a3 : ∫ x, (W x + p * (D x * W x)) ∂μ = (∫ x, W x ∂μ) + ∫ x, p * (D x * W x) ∂μ :=
        integral_add i1 i2
      have a4 : ∫ x, p * (D x * W x) ∂μ = p * ∫ x, D x * W x ∂μ := integral_const_mul _ _
      have a5 : ∫ x, (p ^ 2 + t) / 2 * (D x ^ 2 * W x) ∂μ =
        (p ^ 2 + t) / 2 * ∫ x, D x ^ 2 * W x ∂μ := integral_const_mul _ _
      rw [a1, a2, a3, a4, a5, c0, c1, c2]
    have s2 : ∫ x, E * (W x + p * (D x * W x) + (p ^ 2 + t) / 2 * (D x ^ 2 * W x) + g x * W x) ∂μ =
        E * ∫ x, (W x + p * (D x * W x) + (p ^ 2 + t) / 2 * (D x ^ 2 * W x) + g x * W x) ∂μ :=
      integral_const_mul _ _
    rw [e1, s2, s1]
    field_simp
    ring

end half

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {z : ℝ → ℂ} {j : ℤ} {C₀ T₀ : ℝ}

/-- The first correction of a zero, from the half gap, the height and the two variances. -/
def bendF (k h x y : ℝ) (t : ℂ) : ℂ :=
  -(1 / (4 * (k : ℂ))) * (((x : ℂ) - y) * ((k : ℂ) ^ 2 * t ^ 2 - ((h : ℂ) / (k : ℂ)) ^ 2 + t) +
    2 * Complex.I * ((h : ℂ) / (k : ℂ)) * k * t * ((x : ℂ) + y))

/-- The first correction of a zero. -/
def bend (P : Measure ℝ) (a : ℝ → ℝ) (j : ℤ) (T : ℝ) (t : ℂ) : ℂ :=
  bendF (halfGap (posHalf P) (negHalf P) a T) (height j) (var (posHalf P) a T) (var (negHalf P) a T) t

/-- Two exponentials with a small difference of the factors. -/
theorem solve_exp {X A B : ℂ} (hX : ‖X‖ ≤ 1) (h : Complex.exp X * (1 + A) = 1 + B) :
    ‖X - (B - A)‖ ≤ 2 * ‖X‖ * (‖X‖ + ‖A‖) := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hX
  have h2 : ‖Complex.exp X - 1‖ ≤ 2 * ‖X‖ := Complex.norm_exp_sub_one_le hX
  have e : X - (B - A) = -(Complex.exp X - 1 - X) - (Complex.exp X - 1) * A := by
    linear_combination h
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul]
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg A)
  nlinarith [norm_nonneg X, norm_nonneg A]

set_option maxHeartbeats 1000000 in
/-- **The zeros to second order.** -/
theorem second (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) (hal : ¬ Alone P K) {ε : ℝ} (hε : 0 < ε) : ∃ T₁, 1 ≤ T₁ ∧
      ∀ T, T₁ ≤ T → ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball 0 1) ∧
        (∀ t ∈ ball (0 : ℂ) 1, ‖ω t - bend P a j T t‖ ≤
          ε * spread (posHalf P) (negHalf P) a T) ∧
        ∀ t : ℝ, |t| < 1 → line P a j T t + ω t = z (T + t) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  set q := |height j| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  set U := 2 * q / K + K + 1 with hU
  have hU0 : 0 ≤ U := by positivity
  obtain ⟨C, S₁, hC, hS₁, hω⟩ := local_zero hP hB hz
  obtain ⟨C₁, hC₁, e1⟩ := half_expand hK.le hB.abs_right hU0
  obtain ⟨C₂, hC₂, e2⟩ := half_expand hK.le hB.abs_left hU0
  -- the constant of the quadratic terms
  set Q := ((K + U) ^ 2 + 1) / 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set L := 4 * K * C with hL
  have hL0 : 0 ≤ L := by positivity
  set X := 2 * L * (L + Q + 1) + 2 * C * (K + U + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  set Y := X + C₁ + C₂ + 1 with hY
  have hY0 : 0 < Y := by positivity
  obtain ⟨S₂, hS₂, h3⟩ := third_small hP hB hal (show 0 < min (ε * K / (4 * Y)) (1 / (C₁ + C₂ + 1)) by
    positivity)
  have lim : Tendsto (fun T ↦ (L + C + 1) * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using hB.tendsto_spread.const_mul (L + C + 1)
  obtain ⟨S₃, h4⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds
    (show 0 < min 1 (ε * K / (4 * Y)) by positivity)))
  obtain ⟨S₄, hS₄, hl⟩ := hB.late (η := K / 8) (by positivity)
  refine ⟨max (max S₁ S₂) (max S₃ S₄), hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := hT
  obtain ⟨ω, hd, hzero, hreal⟩ := hω T i1
  refine ⟨ω, hd, fun t ht ↦ ?_, hreal⟩
  obtain ⟨w1, -, w3⟩ := hzero t ht
  have ht1 : ‖t‖ ≤ 1 := (mem_ball_zero_iff.mp ht).le
  have hT0 : 0 < T := hS₄.trans_le i4
  obtain ⟨-, l2, l3⟩ := hl T i4
  have l2 := abs_le.mp l2
  have l3 := abs_le.mp l3
  have g3 := h3 T i2
  have g4 := h4 T i3
  have hv0 := hB.spread_nonneg T
  have x0 := var_nonneg hB.abs_right a T
  have y0 := var_nonneg hB.abs_left a T
  have eS := hB.equal T hT0
  have hS0 := mom_zero_pos hB.abs_right a T
  set v := spread (posHalf P) (negHalf P) a T with hv
  have ev : v = var (posHalf P) a T + var (negHalf P) a T := rfl
  set x := var (posHalf P) a T with hx
  set y := var (negHalf P) a T with hy
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  set d := middle (posHalf P) (negHalf P) a T with hdd
  set m₁ := mean (posHalf P) a T with hm₁
  set m₂ := mean (negHalf P) a T with hm₂
  have em1 : m₁ = d + k := by rw [hdd, hk, middle, halfGap]; ring
  have em2 : m₂ = d - k := by rw [hdd, hk, middle, halfGap]; ring
  have k1 : K / 2 ≤ k := by rw [hk, halfGap]; linarith
  have k2 : k ≤ 2 * K := by rw [hk, halfGap]; linarith
  have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hdK : |d| ≤ K := abs_middle_le hP hB T
  have hb1 := (abs_le.mp (abs_mean_le hB.abs_right a T))
  set S := mom (posHalf P) a 0 T with hS
  set iq : ℂ := ((height j / k : ℝ) : ℂ) * Complex.I with hiq
  have hiqn : ‖iq‖ ≤ 2 * q / K := by
    rw [hiq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hk0, div_le_div_iff₀ hk0 hK]
    nlinarith
  have g4' : (L + C + 1) * v < 1 := g4.trans_le (min_le_left _ _)
  have g4'' : (L + C + 1) * v < ε * K / (4 * Y) := g4.trans_le (min_le_right _ _)
  have cv : C * v ≤ 1 := by
    have : 0 ≤ (L + 1) * v := by positivity
    linarith
  have lv : L * v ≤ 1 := by
    have : 0 ≤ (C + 1) * v := by positivity
    linarith
  -- the point
  set s : ℂ := -(d * t) + iq + ω t with hs
  have hsU : ‖s‖ ≤ U := by
    have h1 : ‖(d : ℂ) * t‖ ≤ K * 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hdK ht1 (norm_nonneg _) hK.le
    have h2 := norm_add₃_le (a := -((d : ℂ) * t)) (b := iq) (c := ω t)
    rw [norm_neg] at h2
    linarith
  have hpt : line P a j T t + ω t = a T + s := by rw [line, hs, hiq]; ring
  obtain ⟨r₁, hr₁, f1⟩ := e1 a T t s ht1 hsU
  obtain ⟨r₂, hr₂, f2⟩ := e2 a T t s ht1 hsU
  rw [hpt, ← cheat_halves hP, f1, f2, eS] at w3
  have h30 : 0 ≤ third (posHalf P) a T := div_nonneg (integral_nonneg fun x ↦ by positivity) hS0.le
  have h30' : 0 ≤ third (negHalf P) a T :=
    div_nonneg (integral_nonneg fun x ↦ by positivity) (eS ▸ hS0.le)
  set A := ((t * m₁ + s) ^ 2 + t) / 2 * x + r₁ with hA
  set B := ((t * m₂ + s) ^ 2 + t) / 2 * y + r₂ with hBd
  -- the equation
  have key : Complex.exp (2 * k * ω t) * (1 + A) = 1 + B := by
    have e3 : Complex.exp (t * m₁ ^ 2 / 2 + s * m₁) =
        -(Complex.exp (2 * k * ω t) * Complex.exp (t * m₂ ^ 2 / 2 + s * m₂)) := by
      have e4 : t * (m₁ : ℂ) ^ 2 / 2 + s * m₁ = 2 * k * ω t + (t * (m₂ : ℂ) ^ 2 / 2 + s * m₂) +
          2 * (height j : ℝ) * Complex.I := by
        have e5 : (k : ℂ) * iq = (height j : ℝ) * Complex.I := by
          rw [hiq]; push_cast; field_simp
        rw [em1, em2, hs]
        push_cast
        linear_combination 2 * e5
      have e6 : Complex.exp (2 * (height j : ℝ) * Complex.I) = -1 := by
        have : 2 * ((height j : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I + j * (2 * Real.pi * Complex.I) := by
          rw [height]; push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [e4, Complex.exp_add, Complex.exp_add, e6]; ring
    rw [e3] at w3
    have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
    have hE := Complex.exp_ne_zero (t * (m₂ : ℂ) ^ 2 / 2 + s * m₂)
    have w4 : (S : ℂ) * Complex.exp (t * (m₂ : ℂ) ^ 2 / 2 + s * m₂) *
        ((1 + B) - Complex.exp (2 * k * ω t) * (1 + A)) = 0 := by
      rw [hA, hBd]
      linear_combination w3
    have w5 := (mul_eq_zero.mp w4).resolve_left (mul_ne_zero hSC hE)
    linear_combination -w5
  have hωv : ‖2 * (k : ℂ) * ω t‖ ≤ L * v := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    calc _ ≤ 2 * (2 * K) * (C * v) := by gcongr
      _ = _ := by rw [hL]; ring
  have hsol := solve_exp (hωv.trans lv) key
  -- the bounds of the two factors
  have quad {m : ℝ} (hm : |m| ≤ K) : ‖((t * m + s) ^ 2 + t) / 2‖ ≤ Q := by
    have h1 : ‖t * m + s‖ ≤ K + U := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hsU)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ht1 hm (abs_nonneg _) zero_le_one).trans (one_mul K).le
    rw [norm_div, Complex.norm_ofNat, hQ]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ht1)) zero_le_two
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have third1 : C₁ * third (posHalf P) a T + C₂ * third (negHalf P) a T ≤
      (C₁ + C₂) * (third (posHalf P) a T + third (negHalf P) a T) := by
    nlinarith [mul_nonneg hC₁ h30', mul_nonneg hC₂ h30]
  have third2 : (C₁ + C₂) * (third (posHalf P) a T + third (negHalf P) a T) ≤ v := by
    have h1 := mul_le_mul_of_nonneg_left (g3.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0))
      (by positivity : 0 ≤ C₁ + C₂)
    refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left hv0 ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hAn : ‖A‖ ≤ (Q + 1) * v := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg x0]
    have h1 := mul_le_mul_of_nonneg_right (quad (abs_mean_le hB.abs_right a T)) x0
    have h2 : Q * x ≤ Q * v := mul_le_mul_of_nonneg_left (by rw [ev]; linarith) hQ0.le
    have h3 : 0 ≤ C₂ * third (negHalf P) a T := mul_nonneg hC₂ h30'
    linarith
  -- the leading term
  have lead : 2 * (k : ℂ) * bend P a j T t =
      ((-(t * k) + iq) ^ 2 + t) / 2 * y - ((t * k + iq) ^ 2 + t) / 2 * x := by
    have h1 (Z : ℂ) : 2 * (k : ℂ) * (-(1 / (4 * k)) * Z) = -(1 / 2) * Z := by field_simp; ring
    have h2 : bend P a j T t = -(1 / (4 * (k : ℂ))) * (((x : ℂ) - y) * ((k : ℂ) ^ 2 * t ^ 2 -
        ((height j : ℝ) / (k : ℂ)) ^ 2 + t) +
          2 * Complex.I * ((height j : ℝ) / (k : ℂ)) * k * t * ((x : ℂ) + y)) := rfl
    rw [h2, h1, hiq, Complex.ofReal_div]
    linear_combination ((x : ℂ) - y) * ((height j : ℝ) / (k : ℂ)) ^ 2 / 2 * Complex.I_sq
  have rest : B - A - 2 * (k : ℂ) * bend P a j T t =
      ω t * (2 * (t * m₂ + s) - ω t) * (y / 2) - ω t * (2 * (t * m₁ + s) - ω t) * (x / 2) +
        (r₂ - r₁) := by
    rw [lead, hA, hBd, em1, em2, hs]
    push_cast
    ring
  have cross {m u : ℝ} (hm : |m| ≤ K) (hu : 0 ≤ u) :
      ‖ω t * (2 * (t * m + s) - ω t) * (u / 2)‖ ≤ C * v * (K + U + 1) * u := by
    have h1 : ‖t * m + s‖ ≤ K + U := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hsU)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ht1 hm (abs_nonneg _) zero_le_one).trans (one_mul K).le
    have h2 : ‖2 * (t * m + s) - ω t‖ ≤ 2 * (K + U + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    have h3 : ‖(u : ℂ) / 2‖ = u / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_ofNat]
    rw [norm_mul, norm_mul, h3]
    calc _ ≤ C * v * (2 * (K + U + 1)) * (u / 2) := by gcongr
      _ = _ := by ring
  have h30s := g3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv0)
  have third3 := third1.trans (mul_le_mul_of_nonneg_left h30s (by positivity : 0 ≤ C₁ + C₂))
  have rest' : ‖B - A - 2 * (k : ℂ) * bend P a j T t‖ ≤
      C * v * (K + U + 1) * v + (C₁ + C₂) * (ε * K / (4 * Y) * v) := by
    have h1 := cross (abs_mean_le hB.abs_left a T) y0
    have h2 := cross (abs_mean_le hB.abs_right a T) x0
    have h3 := (norm_sub_le r₂ r₁).trans (add_le_add hr₂ hr₁)
    have h4 : C * v * (K + U + 1) * v = C * v * (K + U + 1) * y + C * v * (K + U + 1) * x := by
      rw [ev]; ring
    rw [rest]
    refine (norm_add_le _ _).trans ?_
    have h5 := norm_sub_le (ω t * (2 * (t * m₂ + s) - ω t) * (y / 2))
      (ω t * (2 * (t * m₁ + s) - ω t) * (x / 2))
    linarith
  have sol' : ‖2 * (k : ℂ) * ω t - (B - A)‖ ≤ 2 * L * (L + Q + 1) * v * v := by
    refine hsol.trans ?_
    calc _ ≤ 2 * (L * v) * (L * v + (Q + 1) * v) := by gcongr
      _ = _ := by ring
  have all : ‖2 * (k : ℂ) * (ω t - bend P a j T t)‖ ≤ ε * K / 2 * v := by
    have e3 : 2 * (k : ℂ) * (ω t - bend P a j T t) =
        (2 * (k : ℂ) * ω t - (B - A)) + (B - A - 2 * (k : ℂ) * bend P a j T t) := by ring
    rw [e3]
    refine (norm_add_le _ _).trans ((add_le_add sol' rest').trans ?_)
    have h1 : v ≤ ε * K / (4 * Y) := by
      have : 0 ≤ (L + C) * v := by positivity
      linarith
    have h2 : (X + (C₁ + C₂)) * (ε * K / (4 * Y)) ≤ Y * (ε * K / (4 * Y)) :=
      mul_le_mul_of_nonneg_right (by linarith [hY]) (by positivity)
    have h3 : Y * (ε * K / (4 * Y)) = ε * K / 4 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hX0
    have h5 : 0 < ε * K := by positivity
    have h6 : X * v + (C₁ + C₂) * (ε * K / (4 * Y)) ≤ ε * K / 2 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hv0
    have h8 : 0 ≤ C * v * (K + U + 1) * v := by positivity
    have h9 : X * v * v = 2 * L * (L + Q + 1) * v * v + 2 * (C * v * (K + U + 1) * v) := by
      rw [hX]; ring
    linarith
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hk0.le] at all
  have h1 := norm_nonneg (ω t - bend P a j T t)
  have h2 : K * ‖ω t - bend P a j T t‖ ≤ K * (ε / 2 * v) := by
    have : K * ‖ω t - bend P a j T t‖ ≤ 2 * k * ‖ω t - bend P a j T t‖ :=
      mul_le_mul_of_nonneg_right (by linarith) h1
    linarith
  have h3 := le_of_mul_le_mul_left h2 hK
  have h4 : 0 ≤ ε * v := by positivity
  linarith

end MMSE.Two
