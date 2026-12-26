import Bounded.Frame

/-! The weight at a zero with a given index. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

theorem norm_exp_sub_exp_le {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖Complex.exp x - Complex.exp y‖ ≤ exp M * ‖x - y‖ := by
  refine (convex_closedBall (0 : ℂ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := Complex.exp) (fun z _ ↦ (Complex.hasDerivAt_exp z).hasDerivWithinAt) (fun z hz ↦ ?_)
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  exact (Complex.norm_exp_le_exp_norm z).trans (exp_le_exp.mpr (mem_closedBall_zero_iff.mp hz))

theorem norm_sinh_sub_sinh_le {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖Complex.sinh x - Complex.sinh y‖ ≤ exp M * ‖x - y‖ := by
  have h1 := norm_exp_sub_exp_le hx hy
  have h2 := norm_exp_sub_exp_le (M := M) (x := -x) (y := -y) (by rwa [norm_neg]) (by rwa [norm_neg])
  have e : -x - -y = -(x - y) := by ring
  rw [e, norm_neg] at h2
  have e1 : Complex.sinh x - Complex.sinh y = ((Complex.exp x - Complex.exp y) -
      (Complex.exp (-x) - Complex.exp (-y))) / 2 := by
    rw [Complex.sinh, Complex.sinh]
    ring
  rw [e1, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The hyperbolic sine at the limiting zeros. -/
theorem sinh_height (n : ℤ) : Complex.sinh ((height n : ℝ) * Complex.I) = (-1) ^ n * Complex.I := by
  rw [Complex.sinh_mul_I, ← Complex.ofReal_sin]
  congr 1
  have h : sin (height n) = (-1) ^ n := by
    rw [height, show ((n : ℝ) + 1 / 2) * π = π / 2 + n * π by ring, sin_add_int_mul_pi,
      sin_pi_div_two, mul_one]
  rw [h]
  push_cast
  rfl

/-- The weight of a zero. -/
def weight (ρ : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2 / (2 * T)) * deriv (heat ρ T) z

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- The size of the weights. -/
def bigB (p n : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ :=
  2 * mom p a 0 T * halfGap p n a T * exp (a T ^ 2 / (2 * T))

/-- The slope of the phase. -/
def slope (p n : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := middle p n a T + a T / T

/-- The phase and the first correction to the modulus. -/
def phase (p n : Measure ℝ) (a : ℝ → ℝ) (j : ℤ) (T : ℝ) : ℂ :=
  Complex.exp ((height j * slope p n a T / halfGap p n a T : ℝ) * Complex.I -
    (height j ^ 2 / (2 * T * halfGap p n a T ^ 2) : ℝ)) * ((-1) ^ j * Complex.I)

theorem tendsto_shift_div (h : Balance p n K b a a') : Tendsto (fun T ↦ a T / T) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := h.slow.eventually (Metric.closedBall_mem_nhds 0 (show 0 < ε / 4 by positivity))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (h1.and (eventually_gt_atTop b))
  set S := max T₁ 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  have hb : b < S := (hT₁ S (le_max_left _ _)).2
  have h2 (t : ℝ) (ht : 0 ≤ t) := h.shift_le (S := S) (η := ε / 4) hb (fun T hT ↦ by
    simpa using (hT₁ T ((le_max_left _ _).trans hT)).1) ht
  refine ⟨max S (4 * |a S| / ε), fun T hT ↦ ?_⟩
  have h3 : S ≤ T := (le_max_left _ _).trans hT
  have h4 : 4 * |a S| / ε ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  rw [div_le_iff₀ hε] at h4
  have h5 := h2 (T - S) (by linarith)
  rw [add_sub_cancel] at h5
  have h6 : |a T| ≤ |a S| + |a T - a S| := by
    have := abs_add_le (a S) (a T - a S)
    rwa [add_sub_cancel] at this
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hT0, div_lt_iff₀ hT0]
  nlinarith

theorem tendsto_slope (h : Balance p n K b a a') : Tendsto (slope p n a) atTop (𝓝 0) := by
  have h1 := ((h.mean_right.add h.mean_left).div_const 2).add h.tendsto_shift_div
  simpa using h1

omit [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n] in
theorem tendsto_halfGap (h : Balance p n K b a a') : Tendsto (halfGap p n a) atTop (𝓝 K) := by
  have h1 := (h.mean_right.sub h.mean_left).div_const 2
  simpa using h1

omit [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n] in
theorem tendsto_middle (h : Balance p n K b a a') : Tendsto (middle p n a) atTop (𝓝 0) := by
  have h1 := (h.mean_right.add h.mean_left).div_const 2
  simpa using h1

/-- The derivative of the frame is close to the one of the hyperbolic cosine. -/
theorem deriv_frame_near (h : Balance p n K b a a') (U r : ℝ) : ∃ C T₁, 0 ≤ C ∧ b < T₁ ∧
    ∀ T, T₁ ≤ T → K / 2 ≤ halfGap p n a T ∧ halfGap p n a T ≤ 2 * K ∧
      ∀ t u : ℂ, ‖t‖ ≤ r → ‖u‖ ≤ U → ‖deriv (frame p n a T t) u -
        2 * halfGap p n a T * Complex.sinh (halfGap p n a T * u)‖ ≤ C * spread p n a T := by
  obtain ⟨C, T₁, hC, hb, h1⟩ := h.frame_near (U + 1) r
  refine ⟨C, T₁, hC, hb, fun T hT ↦ ?_⟩
  obtain ⟨hk1, hk2, h2⟩ := h1 T hT
  refine ⟨hk1, hk2, fun t u ht hu ↦ ?_⟩
  set k := halfGap p n a T
  have hd : Differentiable ℂ (frame p n a T t) :=
    differentiableOn_univ.mp ((h.heat_frame T).joint.space t (mem_univ _))
  have hc : HasDerivAt (fun u : ℂ ↦ 2 * Complex.cosh (k * u)) (2 * k * Complex.sinh (k * u)) u := by
    have := (((hasDerivAt_id u).const_mul (k : ℂ)).ccosh).const_mul 2
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have hcd : Differentiable ℂ fun u : ℂ ↦ 2 * Complex.cosh (k * u) := by fun_prop
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := u) one_pos
    (hd.sub hcd).diffContOnCl fun v hv ↦ h2 t v ht (by
      have := norm_le_norm_add_norm_sub' v u
      rw [← dist_eq_norm, mem_sphere.mp hv] at this
      linarith)
  rw [div_one] at h3
  rwa [((hd u).hasDerivAt.sub hc).deriv] at h3

end Balance

/-- The derivative of the transform at a zero. -/
theorem Ends.deriv_heat {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K b : ℝ} (hρ : Ends ρ K)
    {a a' : ℝ → ℝ} (h : Balance (posHalf ρ) (negHalf ρ) K b a a') {T : ℝ} (hT : b < T) (u : ℂ) :
    heat ρ T (a T + u) = mom (posHalf ρ) a 0 T *
        Complex.exp (Balance.middle (posHalf ρ) (negHalf ρ) a T * u) *
          Balance.frame (posHalf ρ) (negHalf ρ) a T 0 u ∧
      (heat ρ T (a T + u) = 0 → deriv (heat ρ T) (a T + u) = mom (posHalf ρ) a 0 T *
        Complex.exp (Balance.middle (posHalf ρ) (negHalf ρ) a T * u) *
          deriv (Balance.frame (posHalf ρ) (negHalf ρ) a T 0) u) := by
  have := hρ.halves.neZero_right
  have := hρ.halves.neZero_left
  have e (u : ℂ) : heat ρ T (a T + u) = mom (posHalf ρ) a 0 T *
        Complex.exp (Balance.middle (posHalf ρ) (negHalf ρ) a T * u) *
          Balance.frame (posHalf ρ) (negHalf ρ) a T 0 u := by
    have h1 := h.cheat_frame hT 0 u
    simp only [add_zero, mul_zero, sub_zero, zero_mul] at h1
    rw [cheat_ofReal, cheat_ofReal] at h1
    rw [← h1, ← whole_half hρ, whole]
  refine ⟨e u, fun h0 ↦ ?_⟩
  have hm : (mom (posHalf ρ) a 0 T : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mom_zero_pos h.abs_right a T).ne'
  have hf0 : Balance.frame (posHalf ρ) (negHalf ρ) a T 0 u = 0 := by
    rw [e u] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hm (Complex.exp_ne_zero _))
  have hd : Differentiable ℂ (Balance.frame (posHalf ρ) (negHalf ρ) a T 0) :=
    differentiableOn_univ.mp ((h.heat_frame T).joint.space 0 (mem_univ _))
  set d := Balance.middle (posHalf ρ) (negHalf ρ) a T
  have h2 : HasDerivAt (fun u : ℂ ↦ (mom (posHalf ρ) a 0 T : ℂ) * Complex.exp (d * u) *
      Balance.frame (posHalf ρ) (negHalf ρ) a T 0 u)
      (mom (posHalf ρ) a 0 T * Complex.exp (d * u) *
        deriv (Balance.frame (posHalf ρ) (negHalf ρ) a T 0) u) u := by
    have h3 := ((((hasDerivAt_id u).const_mul (d : ℂ)).cexp).const_mul
      (mom (posHalf ρ) a 0 T : ℂ)).mul (hd u).hasDerivAt
    refine h3.congr_deriv ?_
    rw [hf0]
    simp
  have h4 : deriv (fun u : ℂ ↦ heat ρ T (a T + u)) u = deriv (heat ρ T) (a T + u) :=
    deriv_comp_const_add (heat ρ T) (a T : ℂ) u
  rw [← h4, funext e]
  exact h2.deriv

/-- **Formula for the weights.** -/
theorem Ends.weight_near {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K b : ℝ} (hρ : Ends ρ K)
    {a a' : ℝ → ℝ} (h : Balance (posHalf ρ) (negHalf ρ) K b a a') {z : ℝ → ℂ} {j : ℤ} {C₀ T₀ : ℝ}
    (h0 : ∀ T, T₀ ≤ T → heat ρ T (z T) = 0)
    (hz : ∀ T, T₀ ≤ T → ‖z T - (a T + (height j / Balance.halfGap (posHalf ρ) (negHalf ρ) a T : ℝ) *
      Complex.I)‖ ≤ C₀ * spread (posHalf ρ) (negHalf ρ) a T) :
    ∃ C T₁, 0 ≤ C ∧ ∀ T, T₁ ≤ T → ∃ e : ℂ, ‖e‖ ≤ C * spread (posHalf ρ) (negHalf ρ) a T ∧
      weight ρ T (z T) = Balance.bigB (posHalf ρ) (negHalf ρ) a T *
        (Balance.phase (posHalf ρ) (negHalf ρ) a j T + e) := by
  have := hρ.halves.neZero_right
  have := hρ.halves.neZero_left
  have hK := h.pos
  set p := posHalf ρ
  set n := negHalf ρ
  set k := Balance.halfGap p n a with hk
  set v := spread p n a with hv
  set q := |height j| with hq
  have hv0 (T : ℝ) : 0 ≤ v T := h.spread_nonneg T
  have hq0 : 0 ≤ q := abs_nonneg _
  obtain ⟨C₁, T₁, hC₁, hb, h1⟩ := h.deriv_frame_near (2 * q / K + 1) 0
  have hsmall : ∀ᶠ T in atTop, |C₀| * v T ≤ 1 := by
    have := h.tendsto_spread.const_mul |C₀|
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  have hsl : ∀ᶠ T in atTop, |Balance.slope p n a T| ≤ 1 := by
    have := h.tendsto_slope.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hsmall.and (hsl.and
    ((eventually_ge_atTop T₁).and ((eventually_ge_atTop T₀).and (eventually_ge_atTop 1)))))
  set U := 2 * q / K + 1 with hU
  have hU1 : 1 ≤ U := by
    have : 0 ≤ 2 * q / K := by positivity
    linarith
  -- sizes of the three factors
  set M := 2 * K * U + U + U ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨exp M * (1 + U) * |C₀| * (exp M) + exp M * (C₁ / K + exp M * (2 * K * |C₀|)), T₂,
    by positivity, fun T hT ↦ ?_⟩
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hT₂ T hT
  obtain ⟨hk1, hk2, h3⟩ := h1 T hs3
  have hk0 : 0 < k T := by linarith
  have hkc : (k T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hT0 : 0 < T := by linarith
  set u : ℂ := z T - a T with hu
  set u₀ : ℂ := (height j / k T : ℝ) * Complex.I with hu₀
  have hzu : z T = a T + u := by rw [hu]; ring
  have hdist : ‖u - u₀‖ ≤ |C₀| * v T := by
    have h4 := hz T hs4
    have e : u - u₀ = z T - (a T + (height j / k T : ℝ) * Complex.I) := by rw [hu, hu₀]; ring
    rw [e]
    exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hv0 T))
  have hu₀n : ‖u₀‖ ≤ 2 * q / K := by
    rw [hu₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hk0, div_le_div_iff₀ hk0 hK]
    nlinarith
  have hun : ‖u‖ ≤ U := by
    have := norm_le_norm_add_norm_sub' u u₀
    linarith
  have hu₀U : ‖u₀‖ ≤ U := by linarith
  -- the exponential factor
  set E : ℂ → ℂ := fun w ↦ (Balance.slope p n a T : ℝ) * w + w ^ 2 / (2 * T) with hE
  have hslope : ‖((Balance.slope p n a T : ℝ) : ℂ)‖ ≤ 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hinv : ‖(1 / (2 * T) : ℂ)‖ ≤ 1 := by
    have e : (1 / (2 * T) : ℂ) = ((1 / (2 * T) : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have hEn (w : ℂ) (hw : ‖w‖ ≤ U) : ‖E w‖ ≤ M := by
    have e : E w = (Balance.slope p n a T : ℝ) * w + w ^ 2 * (1 / (2 * T)) := by
      simp only [hE]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h4 : ‖((Balance.slope p n a T : ℝ) : ℂ)‖ * ‖w‖ ≤ 1 * U := by gcongr
    have h5 : ‖w‖ ^ 2 * ‖(1 / (2 * T) : ℂ)‖ ≤ U ^ 2 * 1 := by gcongr
    have h6 : 0 ≤ 2 * K * U := by positivity
    linarith
  have hEd : ‖E u - E u₀‖ ≤ (1 + U) * (|C₀| * v T) := by
    have e : E u - E u₀ = ((Balance.slope p n a T : ℝ) + (u + u₀) * (1 / (2 * T))) * (u - u₀) := by
      simp only [hE]; ring
    have e2 : (u + u₀) * (1 / (2 * T) : ℂ) = (u + u₀) / 2 * ((1 / T : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e, norm_mul]
    refine mul_le_mul ?_ hdist (norm_nonneg _) (by linarith)
    refine (norm_add_le _ _).trans (add_le_add hslope ?_)
    rw [e2, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h4 : ‖u + u₀‖ / 2 ≤ U := by linarith [norm_add_le u u₀]
    have h5 : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hs5
    calc _ ≤ U * 1 := mul_le_mul h4 h5 (by positivity) (by linarith)
      _ = U := mul_one _
  -- the derivative
  set D := deriv (Balance.frame p n a T 0) u / (2 * k T) with hD
  have hku₀ : (k T : ℂ) * u₀ = (height j : ℝ) * Complex.I := by
    rw [hu₀]; push_cast; field_simp
  have hkn (w : ℂ) (hw : ‖w‖ ≤ U) : ‖(k T : ℂ) * w‖ ≤ M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h4 : k T * ‖w‖ ≤ 2 * K * U := by gcongr
    have h5 : 0 ≤ U ^ 2 := by positivity
    linarith
  have hDn : ‖D - (-1) ^ j * Complex.I‖ ≤ (C₁ / K + exp M * (2 * K * |C₀|)) * v T := by
    have h4 := h3 0 u (by simp) hun
    have h5 : ‖D - Complex.sinh (k T * u)‖ ≤ C₁ / K * v T := by
      have e : D - Complex.sinh (k T * u) = (deriv (Balance.frame p n a T 0) u -
          2 * k T * Complex.sinh (k T * u)) / (2 * k T) := by
        rw [hD]; field_simp
      have e2 : ‖(2 * (k T : ℂ))‖ = 2 * k T := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hk0.le]
      rw [e, norm_div, e2, div_le_iff₀ (by positivity)]
      refine h4.trans ?_
      have h6 : 0 ≤ C₁ * v T := mul_nonneg hC₁ (hv0 T)
      calc C₁ * v T = C₁ / K * v T * K := by field_simp
        _ ≤ C₁ / K * v T * (2 * k T) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (hv0 T))
    have h6 := norm_sinh_sub_sinh_le (hkn u hun) (hkn u₀ hu₀U)
    rw [hku₀, sinh_height, ← hku₀, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hk0.le] at h6
    have h7 : k T * ‖u - u₀‖ ≤ 2 * K * (|C₀| * v T) := by gcongr
    have h8 : exp M * (k T * ‖u - u₀‖) ≤ exp M * (2 * K * (|C₀| * v T)) := by gcongr
    have e : D - (-1) ^ j * Complex.I = (D - Complex.sinh (k T * u)) +
        (Complex.sinh (k T * u) - (-1) ^ j * Complex.I) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hDb : ‖((-1) ^ j * Complex.I : ℂ)‖ = 1 := by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I, one_mul]
  -- assembly
  refine ⟨Complex.exp (E u) * D - Complex.exp (E u₀) * ((-1) ^ j * Complex.I), ?_, ?_⟩
  · have e : Complex.exp (E u) * D - Complex.exp (E u₀) * ((-1) ^ j * Complex.I) =
        (Complex.exp (E u) - Complex.exp (E u₀)) * ((-1) ^ j * Complex.I) +
          Complex.exp (E u) * (D - (-1) ^ j * Complex.I) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (Complex.exp (E u) - Complex.exp (E u₀)), norm_mul (Complex.exp (E u)), hDb,
      mul_one]
    have h4 := norm_exp_sub_exp_le (hEn u hun) (hEn u₀ hu₀U)
    have h5 : ‖Complex.exp (E u)‖ ≤ exp M :=
      (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (hEn u hun))
    have h6 : exp M * ‖E u - E u₀‖ ≤ exp M * ((1 + U) * (|C₀| * v T)) := by gcongr
    have h7 : ‖Complex.exp (E u)‖ * ‖D - (-1) ^ j * Complex.I‖ ≤
        exp M * ((C₁ / K + exp M * (2 * K * |C₀|)) * v T) := by gcongr
    have h8 : exp M * ((1 + U) * (|C₀| * v T)) ≤ exp M * (1 + U) * |C₀| * exp M * v T := by
      have h9 : 0 ≤ exp M * (1 + U) * |C₀| * v T := mul_nonneg (by positivity) (hv0 T)
      have h10 : 1 ≤ exp M := one_le_exp hM0
      nlinarith
    linarith
  · have h4 : deriv (heat ρ T) (a T + u) = mom p a 0 T *
        Complex.exp (Balance.middle p n a T * u) * deriv (Balance.frame p n a T 0) u :=
      (hρ.deriv_heat h (hb.trans_le hs3) u).2 (by rw [← hzu]; exact h0 T hs4)
    have h5 : Balance.phase p n a j T = Complex.exp (E u₀) * ((-1) ^ j * Complex.I) := by
      rw [Balance.phase]
      congr 2
      have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT0.ne'
      have h6 : u₀ ^ 2 = -(height j / k T : ℂ) ^ 2 := by
        rw [hu₀, mul_pow, Complex.I_sq]
        push_cast
        ring
      simp only [hE]
      rw [h6, hu₀]
      push_cast
      change _ * _ / (k T : ℂ) * _ - _ / (2 * T * (k T : ℂ) ^ 2) = _
      field_simp
      ring
    rw [h5, add_sub_cancel, weight, hzu, h4, hD, Balance.bigB]
    have h6 : Complex.exp ((a T + u) ^ 2 / (2 * T)) * Complex.exp (Balance.middle p n a T * u) =
        Complex.exp (a T ^ 2 / (2 * T)) * Complex.exp (E u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [hE, Balance.slope]
      push_cast
      have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT0.ne'
      field_simp
      ring
    push_cast
    change _ = 2 * (mom p a 0 T : ℂ) * (k T) * _ * _
    have h8 : 2 * (k T : ℂ) * (deriv (Balance.frame p n a T 0) u / (2 * k T)) =
        deriv (Balance.frame p n a T 0) u := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hkc)
    linear_combination (mom p a 0 T : ℂ) * deriv (Balance.frame p n a T 0) u * h6 -
      (mom p a 0 T : ℂ) * Complex.exp (a T ^ 2 / (2 * T)) * Complex.exp (E u) * h8

end MMSE.Bounded.Tilt
