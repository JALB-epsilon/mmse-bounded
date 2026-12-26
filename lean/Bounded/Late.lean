import Bounded.Weight

/-! Distinct zeros have distinct indices, and the limits of the weights. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- A function with derivative close to a nonzero constant is injective. -/
theorem injective_of_deriv_near {f f' : ℂ → ℂ} {S : Set ℂ} (hS : Convex ℝ S) {c : ℂ}
    (hf : ∀ u ∈ S, HasDerivAt f (f' u) u) (hd : ∀ u ∈ S, ‖f' u - c‖ ≤ ‖c‖ / 2) (hc : c ≠ 0)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (h : f x = f y) : x = y := by
  have h1 := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ f u - c * u)
    (f' := fun u ↦ f' u - c * 1) (C := ‖c‖ / 2)
    (fun u hu ↦ ((hf u hu).sub ((hasDerivAt_id u).const_mul c)).hasDerivWithinAt)
    (fun u hu ↦ by rw [mul_one]; exact hd u hu) hx hy
  have e : f y - c * y - (f x - c * x) = -(c * (y - x)) := by rw [h]; ring
  rw [e, norm_neg, norm_mul] at h1
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h2 : ‖y - x‖ = 0 := by
    have := norm_nonneg (y - x)
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K b : ℝ} {a a' : ℝ → ℝ}

/-- A zero that follows the index `j` up to a multiple of the variances. -/
structure Follows (ρ : Measure ℝ) (a : ℝ → ℝ) (z : ℝ → ℂ) (j : ℤ) (C T₁ : ℝ) : Prop where
  zero : ∀ T, T₁ ≤ T → heat ρ T (z T) = 0
  near : ∀ T, T₁ ≤ T → ‖z T - (a T + (height j / Balance.halfGap (posHalf ρ) (negHalf ρ) a T : ℝ) *
    Complex.I)‖ ≤ C * spread (posHalf ρ) (negHalf ρ) a T
  weight : ∀ T, T₁ ≤ T → ∃ e : ℂ, ‖e‖ ≤ C * spread (posHalf ρ) (negHalf ρ) a T ∧
    weight ρ T (z T) = Balance.bigB (posHalf ρ) (negHalf ρ) a T *
      (Balance.phase (posHalf ρ) (negHalf ρ) a j T + e)

/-- Every continuous zero follows an index. -/
theorem Ends.exists_follows (h : Ends ρ K) : ∃ a a' : ℝ → ℝ,
    Balance (posHalf ρ) (negHalf ρ) K 0 a a' ∧ ∀ (z : ℝ → ℂ) (T₀ : ℝ), ContinuousOn z (Ici T₀) →
      (∀ T, T₀ ≤ T → heat ρ T (z T) = 0) → ∃ (j : ℤ) (C T₁ : ℝ), Follows ρ a z j C T₁ := by
  have := h.halves.neZero_right
  have := h.halves.neZero_left
  obtain ⟨a, a', hb, hz⟩ := h.index
  refine ⟨a, a', hb, fun z T₀ hc h0 ↦ ?_⟩
  obtain ⟨j, C, T₁, h1⟩ := hz z T₀ hc h0
  obtain ⟨C', T₂, hC', h2⟩ := h.weight_near hb (z := z) (j := j) (C₀ := C) (T₀ := max T₀ T₁)
    (fun T hT ↦ h0 T ((le_max_left _ _).trans hT)) fun T hT ↦ h1 T ((le_max_right _ _).trans hT)
  have hv0 (T : ℝ) : 0 ≤ spread (posHalf ρ) (negHalf ρ) a T := hb.spread_nonneg T
  refine ⟨j, max C C', max (max T₀ T₁) T₂, fun T hT ↦ h0 T ?_, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  · exact (h1 T ((le_max_right _ _).trans ((le_max_left _ _).trans hT))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hv0 T))
  · obtain ⟨e, he, hw⟩ := h2 T ((le_max_right _ _).trans hT)
    exact ⟨e, he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hv0 T)), hw⟩

theorem Balance.tendsto_phase [NeZero (posHalf ρ)] [NeZero (negHalf ρ)]
    (h : Balance (posHalf ρ) (negHalf ρ) K b a a') (j : ℤ) :
    Tendsto (Balance.phase (posHalf ρ) (negHalf ρ) a j) atTop (𝓝 ((-1) ^ j * Complex.I)) := by
  have hK := h.pos
  have h1 : Tendsto (fun T ↦ height j * Balance.slope (posHalf ρ) (negHalf ρ) a T /
      Balance.halfGap (posHalf ρ) (negHalf ρ) a T) atTop (𝓝 0) := by
    have := (h.tendsto_slope.const_mul (height j)).div h.tendsto_halfGap hK.ne'
    simpa using this
  have h2 : Tendsto (fun T ↦ height j ^ 2 / (2 * T *
      Balance.halfGap (posHalf ρ) (negHalf ρ) a T ^ 2)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun T : ℝ ↦ 2 * T * Balance.halfGap (posHalf ρ) (negHalf ρ) a T ^ 2) atTop
        atTop := (tendsto_id.const_mul_atTop two_pos).atTop_mul_pos (by positivity : 0 < K ^ 2)
          (h.tendsto_halfGap.pow 2)
    exact tendsto_const_nhds.div_atTop h3
  have h3 : Continuous fun q : ℝ × ℝ ↦
      Complex.exp ((q.1 : ℂ) * Complex.I - (q.2 : ℂ)) * ((-1) ^ j * Complex.I) := by fun_prop
  have h4 := (h3.tendsto (0, 0)).comp (h1.prodMk_nhds h2)
  simpa using h4

/-- At late times a followed zero is simple. -/
theorem Follows.simple (hρ : Ends ρ K) (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    {z : ℝ → ℂ} {j : ℤ} {C T₁ : ℝ} (hz : Follows ρ a z j C T₁) :
    ∀ᶠ T in atTop, deriv (heat ρ T) (z T) ≠ 0 := by
  have := hρ.halves.neZero_right
  have := hρ.halves.neZero_left
  have h1 : Tendsto (fun T ↦ C * spread (posHalf ρ) (negHalf ρ) a T) atTop (𝓝 0) := by
    simpa using h.tendsto_spread.const_mul C
  have h2 := (h.tendsto_phase j).norm
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I, one_mul] at h2
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    h2.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), eventually_ge_atTop T₁,
    h.tendsto_halfGap.eventually (lt_mem_nhds h.pos)] with T h3 h4 h5 h6 h0
  obtain ⟨e, he, hw⟩ := hz.weight T h5
  rw [Tilt.weight, h0, mul_zero, eq_comm, mul_eq_zero] at hw
  have hB : Balance.bigB (posHalf ρ) (negHalf ρ) a T ≠ 0 := by
    have := mom_zero_pos h.abs_right a T
    unfold Balance.bigB
    positivity
  have h7 := hw.resolve_left (Complex.ofReal_ne_zero.mpr hB)
  have h8 : ‖Balance.phase (posHalf ρ) (negHalf ρ) a j T‖ = ‖e‖ := by
    rw [eq_neg_of_add_eq_zero_left h7, norm_neg]
  linarith

/-- Two zeros with the same index coincide at late times. -/
theorem Follows.eventually_eq (hρ : Ends ρ K) (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    {z w : ℝ → ℂ} {j : ℤ} {C C' T₁ T₂ : ℝ} (hz : Follows ρ a z j C T₁)
    (hw : Follows ρ a w j C' T₂) : ∀ᶠ T in atTop, z T = w T := by
  have := hρ.halves.neZero_right
  have := hρ.halves.neZero_left
  have hK := h.pos
  set p := posHalf ρ
  set n := negHalf ρ
  set q := |height j| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  obtain ⟨C₁, T₃, hC₁, hb, h1⟩ := h.deriv_frame_near (2 * q / K + 1) 0
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (1 / (32 * K * exp (2 * K * (2 * q / K + 1)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min one_pos (by positivity)
  have hsm (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, A * spread p n a T < ε := by
    have : Tendsto (fun T ↦ A * spread p n a T) atTop (𝓝 0) := by
      simpa using h.tendsto_spread.const_mul A
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [hsm C hη0, hsm C' hη0, hsm C₁ (show 0 < K / 4 by positivity),
    eventually_ge_atTop T₁, eventually_ge_atTop T₂, eventually_ge_atTop T₃]
    with T h2 h3 h4 h5 h6 h7
  obtain ⟨hk1, hk2, h8⟩ := h1 T h7
  set k := Balance.halfGap p n a T with hk
  have hk0 : 0 < k := by linarith
  set u₀ : ℂ := (height j / k : ℝ) * Complex.I with hu₀
  have hu₀n : ‖u₀‖ ≤ 2 * q / K := by
    rw [hu₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hk0, div_le_div_iff₀ hk0 hK]
    nlinarith
  have hzu : z T - a T ∈ ball u₀ η := by
    rw [mem_ball_iff_norm, hu₀, sub_sub]
    exact (hz.near T h5).trans_lt h2
  have hwu : w T - a T ∈ ball u₀ η := by
    rw [mem_ball_iff_norm, hu₀, sub_sub]
    exact (hw.near T h6).trans_lt h3
  have hzero (x : ℂ) (hx : heat ρ T x = 0) : Balance.frame p n a T 0 (x - a T) = 0 := by
    have h9 := (hρ.deriv_heat h (hb.trans_le h7) (x - a T)).1
    rw [add_sub_cancel, hx] at h9
    exact (mul_eq_zero.mp h9.symm).resolve_left (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mom_zero_pos h.abs_right a T).ne') (Complex.exp_ne_zero _))
  have hd : Differentiable ℂ (Balance.frame p n a T 0) :=
    differentiableOn_univ.mp ((h.heat_frame T).joint.space 0 (mem_univ _))
  have hcn : ‖(2 * k * ((-1) ^ j * Complex.I) : ℂ)‖ = 2 * k := by
    rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I,
      one_mul, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have h9 := injective_of_deriv_near (convex_ball u₀ η) (c := 2 * k * ((-1) ^ j * Complex.I))
    (fun u _ ↦ (hd u).hasDerivAt) (fun u hu ↦ ?_) (norm_pos_iff.mp (by rw [hcn]; positivity))
    hzu hwu ((hzero _ (hz.zero T h5)).trans (hzero _ (hw.zero T h6)).symm)
  · exact sub_left_injective h9
  · have hu1 : ‖u - u₀‖ ≤ η := (mem_ball_iff_norm.mp hu).le
    have hun : ‖u‖ ≤ 2 * q / K + 1 := by
      have := norm_le_norm_add_norm_sub' u u₀
      linarith [min_le_left (1 : ℝ) (1 / (32 * K * exp (2 * K * (2 * q / K + 1))))]
    have hkn (w : ℂ) (hw : ‖w‖ ≤ 2 * q / K + 1) : ‖(k : ℂ) * w‖ ≤ 2 * K * (2 * q / K + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
      gcongr
    have hku₀ : (k : ℂ) * u₀ = (height j : ℝ) * Complex.I := by
      have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
      rw [hu₀]; push_cast; field_simp
    have h10 := h8 0 u (by simp) hun
    have h11 := norm_sinh_sub_sinh_le (hkn u hun) (hkn u₀ (by linarith))
    rw [hku₀, sinh_height, ← hku₀, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hk0.le] at h11
    have h12 : exp (2 * K * (2 * q / K + 1)) * (k * ‖u - u₀‖) ≤ 1 / 16 := by
      have h13 : η ≤ 1 / (32 * K * exp (2 * K * (2 * q / K + 1))) := by
        rw [hη]; exact min_le_right _ _
      calc _ ≤ exp (2 * K * (2 * q / K + 1)) *
            (2 * K * (1 / (32 * K * exp (2 * K * (2 * q / K + 1))))) := by
            gcongr
            exact hu1.trans h13
        _ = 1 / 16 := by field_simp; norm_num
    have e : deriv (Balance.frame p n a T 0) u - 2 * k * ((-1) ^ j * Complex.I) =
        (deriv (Balance.frame p n a T 0) u - 2 * k * Complex.sinh (k * u)) +
          2 * k * (Complex.sinh (k * u) - (-1) ^ j * Complex.I) := by ring
    rw [e, hcn]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h14 : 2 * k * ‖Complex.sinh (k * u) - (-1) ^ j * Complex.I‖ ≤ 2 * k * (1 / 16) := by
      gcongr
      exact h11.trans h12
    linarith

end MMSE.Bounded.Tilt
