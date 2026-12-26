import Two.Shift

/-! The two functions to which the comparison applies: the difference of the two laws, whose winning mode
is lower, and the law itself, whose winning mode is the last one. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- A function that is uniformly close to a multiple of a mode is won by this mode. -/
theorem wins_of_near {V : ℝ → ℝ → ℂ} {c : ℝ → ℂ} {ε : ℝ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hV : ∀ᶠ T in atTop, Continuous (V T)) (hc : ∀ᶠ T in atTop, c T ≠ 0)
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ᶠ T in atTop, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖V T x - c T * mode j x‖ ≤ ‖c T‖ * ε T) :
    (∀ᶠ T in atTop, 0 < size V T) ∧
      Tendsto (fun T ↦ ‖coef (V T) j‖ ^ 2 / size V T) atTop (𝓝 1) := by
  have cm := continuous_mode j
  let W : ℝ → ℝ → ℂ := fun T x ↦ V T x / c T
  have near : ∀ᶠ T in atTop, c T ≠ 0 ∧ Continuous (W T) ∧ 0 ≤ ε T ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ‖W T x - mode j x‖ ≤ ε T := by
    filter_upwards [hV, hc, h] with T h1 h2 h3
    have hc0 := norm_pos_iff.mpr h2
    have key : ∀ x ∈ Icc (-1 : ℝ) 1, ‖W T x - mode j x‖ ≤ ε T := fun x hx ↦ by
      have e : W T x - mode j x = (V T x - c T * mode j x) / c T := by
        simp only [W]; field_simp
      rw [e, norm_div, div_le_iff₀ hc0]
      exact (h3 x hx).trans_eq (mul_comm _ _)
    exact ⟨h2, h1.div_const _, (norm_nonneg _).trans (key 0 (by simp)), key⟩
  -- the component and the energy after the division
  have l1 : Tendsto (fun T ↦ coef (W T) j) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun T ↦ 2 * ε T) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hε.const_mul 2)
    filter_upwards [near] with T ⟨_, h2, h3, h4⟩
    have e0 : (1 : ℂ) = coef (fun x ↦ (mode j x : ℂ)) j := by
      have h5 : coef (fun x ↦ (mode j x : ℂ)) j = ((∫ x in (-1 : ℝ)..1, mode j x ^ 2 : ℝ) : ℂ) := by
        refine Eq.trans ?_ intervalIntegral.integral_ofReal
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only
        push_cast; ring
      rw [h5, int_mode_sq hj, Complex.ofReal_one]
    rw [e0, ← coef_sub h2 (by fun_prop), coef]
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1) (C := ε T)
      (f := fun x ↦ (mode j x : ℂ) * (W T x - mode j x)) fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_mode_le j x)).trans
          (h4 x (Ioc_subset_Icc_self hx))
    refine q.trans (le_of_eq ?_)
    rw [show (1 : ℝ) - -1 = 2 by norm_num, abs_two, mul_comm]
  have l2 : Tendsto (fun T ↦ size W T) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun T ↦ 2 * (ε T * (2 + ε T))) atTop (𝓝 0) := by
      simpa using (hε.mul (hε.const_add 2)).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ lim
    filter_upwards [near] with T ⟨_, h2, h3, h4⟩
    have e : size W T - 1 = ∫ x in (-1 : ℝ)..1, (‖W T x‖ ^ 2 - mode j x ^ 2) := by
      have h5 : ∫ x in (-1 : ℝ)..1, (‖W T x‖ ^ 2 - mode j x ^ 2) =
          (∫ x in (-1 : ℝ)..1, ‖W T x‖ ^ 2) - ∫ x in (-1 : ℝ)..1, mode j x ^ 2 :=
        intervalIntegral.integral_sub ((h2.norm.pow 2).intervalIntegrable _ _)
          ((cm.pow 2).intervalIntegrable _ _)
      rw [h5, int_mode_sq hj, size]
    rw [e]
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := ε T * (2 + ε T)) (f := fun x ↦ ‖W T x‖ ^ 2 - mode j x ^ 2) fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        have b1 := h4 x (Ioc_subset_Icc_self hx)
        have b2 := (abs_norm_sub_norm_le (W T x) (mode j x : ℂ)).trans b1
        rw [Complex.norm_real, Real.norm_eq_abs] at b2
        have b3 := abs_mode_le j x
        have b4 := abs_le.mp b2
        beta_reduce
        rw [Real.norm_eq_abs, ← sq_abs (mode j x)]
        have e2 : ‖W T x‖ ^ 2 - |mode j x| ^ 2 = (‖W T x‖ - |mode j x|) * (‖W T x‖ + |mode j x|) := by
          ring
        rw [e2, abs_mul]
        refine mul_le_mul b2 ?_ (abs_nonneg _) h3
        rw [abs_of_nonneg (by positivity)]
        linarith
    refine q.trans (le_of_eq ?_)
    rw [show (1 : ℝ) - -1 = 2 by norm_num, abs_two, mul_comm]
  have back : ∀ᶠ T in atTop, c T ≠ 0 ∧ size V T = ‖c T‖ ^ 2 * size W T ∧
      coef (V T) j = c T * coef (W T) j := by
    filter_upwards [hc] with T h2
    refine ⟨h2, ?_, ?_⟩
    · rw [size, size, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [W]
      rw [norm_div]
      have := norm_ne_zero_iff.mpr h2
      field_simp
    · simp only [W]
      rw [coef_quot]
      field_simp
  constructor
  · filter_upwards [back, l2.eventually (lt_mem_nhds one_pos)] with T ⟨h2, h3, _⟩ h4
    have := norm_pos_iff.mpr h2
    rw [h3]; positivity
  · have l3 : Tendsto (fun T ↦ ‖coef (W T) j‖ ^ 2 / size W T) atTop (𝓝 1) := by
      have := (l1.norm.pow 2).div l2 one_ne_zero
      simpa using this
    refine l3.congr' ?_
    filter_upwards [back] with T ⟨h2, h3, h4⟩
    rw [h3, h4, norm_mul, mul_pow]
    exact (mul_div_mul_left _ _ (by simpa using h2)).symm

theorem wave_continuous {μ : Measure ℝ} {f : ℝ → ℝ} {K : ℝ} (h : Dens μ f K) {z z' w : ℝ → ℂ} (T : ℝ) :
    Continuous (wave μ f z z' w T) := by
  have h1 : Continuous (tr μ f T) := (h.differentiable T).continuous
  have h2 : Continuous fun x : ℝ ↦ tr μ f T (mid z w T + half z w T * x * Complex.I) :=
    h1.comp (by fun_prop)
  have h3 : Continuous fun x ↦ Complex.exp (-gauge (half z w) (imPart z') (rePart z') T x) := by
    unfold gauge; fun_prop
  exact h3.mul h2

theorem Track.up {P : Measure ℝ} {a : ℝ → ℝ} {l : ℕ} {z z' z'' w w' : ℝ → ℂ} {g g₁ : ℝ → ℝ} {C T₀ T₁ : ℝ}
    (h : Track P a l z z' z'' w w' g C T₀) (hT : T₀ ≤ T₁) (hg : ∀ T, T₁ < T → g T ≤ g₁ T)
    (hs : Summed g₁ T₁) (hl : Tendsto g₁ atTop (𝓝 0)) : Track P a l z z' z'' w w' g₁ C T₁ := by
  have sub : Ioi T₁ ⊆ Ioi T₀ := Ioi_subset_Ioi hT
  have up (T : ℝ) (h1 : T₁ < T) : C * g T ≤ C * g₁ T := mul_le_mul_of_nonneg_left (hg T h1) h.nonneg
  have s {T : ℝ} (h1 : T₁ < T) : T₀ < T := hT.trans_lt h1
  exact ⟨h.nonneg, h.one.trans hT, fun T h1 ↦ h.dz T (s h1), fun T h1 ↦ h.dz' T (s h1),
    fun T h1 ↦ h.dw T (s h1), h.cz'.mono sub, h.cz''.mono sub, h.cw'.mono sub,
    fun T h1 ↦ (h.near T (s h1)).trans (up T h1), fun T h1 ↦ (h.speed T (s h1)).trans (up T h1),
    fun T h1 ↦ (h.accel T (s h1)).trans (up T h1), fun T h1 ↦ (h.im T (s h1)).trans (up T h1),
    fun T h1 ↦ (h.vel T (s h1)).trans (up T h1), fun T h1 ↦ (h.bound T (s h1)).trans (hg T h1), hs, hl,
    h.small⟩

variable {P : Measure ℝ} {K : ℝ} {a a' : ℝ → ℝ} {l : ℕ} {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ}

/-- The same zero without the correction. -/
theorem Fine.plain (h : Fine P a l z z' z'' w w' C T₀) :
    Fine P a l z z' z'' (fun _ ↦ 0) (fun _ ↦ 0) C T₀ := by
  have t := h.track
  have pos (T : ℝ) (hT : T₀ < T) := mul_nonneg t.nonneg (t.bound T hT)
  exact ⟨⟨t.nonneg, t.one, t.dz, t.dz', fun T _ ↦ hasDerivAt_const T 0, t.cz', t.cz'', continuousOn_const,
    t.near, t.speed, t.accel, fun T hT ↦ by simpa using pos T hT, fun T hT ↦ by simpa using pos T hT,
    t.bound, t.sum, t.lim, tendsto_const_nhds⟩, h.height₀, h.height₁, h.height₂,
    ⟨1, 0, one_pos, le_rfl, Eventually.of_forall fun T ↦ by simp⟩⟩

/-- The constant density. -/
def one : ℝ → ℝ := fun _ ↦ 1

theorem tr_one (P : Measure ℝ) (T : ℝ) (ζ : ℂ) : tr P one T ζ = heat P T ζ := by
  simp [tr, one, heat]

theorem one_dens [IsFiniteMeasure P] (hP : Ends P K) : Dens P one K :=
  ⟨hP.pos.le, integrable_const 1, hP.bound.mono fun _ h1 h2 ↦ absurd h1 (not_le.mpr h2)⟩

theorem cos_mode (l : ℕ) (x : ℝ) :
    Real.cos (height l * x) = Real.sin (height l) * mode (2 * l + 1) x := by
  have h1 : Real.cos (height l) = 0 := by
    rw [height, Real.cos_eq_zero_iff]
    exact ⟨l, by push_cast; ring⟩
  have h2 : mode (2 * l + 1) x = Real.sin (height l * x + height l) := by
    rw [mode, Two.angle, height]; congr 1; push_cast; ring
  have h3 : Real.sin (height l) * Real.sin (height l) = 1 := by
    have := Real.sin_sq_add_cos_sq (height l)
    rw [h1] at this; nlinarith
  rw [h2, Real.sin_add, h1, mul_zero, zero_add]
  linear_combination -(Real.cos (height l * x)) * h3

set_option maxHeartbeats 1000000 in
/-- **The law itself on the segment** is won by its last mode. -/
theorem Fine.own [IsFiniteMeasure P] (h : Fine P a l z z' z'' (fun _ ↦ 0) (fun _ ↦ 0) C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') (hv : Slow (spread (posHalf P) (negHalf P) a))
    (h0 : ∀ T, T₀ < T → heat P T (z T) = 0) :
    Won P K a a' l z z' z'' (fun _ ↦ 0) (fun _ ↦ 0) C T₀ P one K (2 * l + 1) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  have hh := height_pos l
  have hC := h.track.nonneg
  have hd := one_dens hP
  have t := h.track
  set w : ℝ → ℂ := fun _ ↦ 0 with hw
  obtain ⟨S₁, hS₁, hgeo⟩ := t.geometry hP hB
  set U := 4 * height l / K + 1 with hU
  have hU0 : 0 < U := by positivity
  obtain ⟨D, S₂, hD, -, hfr⟩ := hB.frame_near U 1
  set N := K * C + 2 * (4 * height l / K * C) with hN
  have hN0 : 0 ≤ N := by positivity
  set E := 2 * K * U + height l + 1 with hE
  have hE0 : 0 < E := by positivity
  set c : ℝ → ℂ := fun T ↦ 2 * mom (posHalf P) a 0 T * Real.sin (height l) with hc
  set v := spread (posHalf P) (negHalf P) a with hvd
  set G := Real.exp E * (2 * K * C + 2 * K * (2 * C)) + D + 2 * N * (Real.exp E + D) with hG
  have hG0 : 0 ≤ G := by positivity
  have hsin : |Real.sin (height l)| = 1 := by
    have h1 := cos_mode l 0
    have h2 : Real.cos (height l) = 0 := by
      rw [height, Real.cos_eq_zero_iff]; exact ⟨l, by push_cast; ring⟩
    have h3 := Real.sin_sq_add_cos_sq (height l)
    rw [h2] at h3
    have h4 : |Real.sin (height l)| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.sin (height l))]
  have lim (x : ℝ) : Tendsto (fun T ↦ x * v T) atTop (𝓝 0) := by simpa using hv.lim.const_mul x
  have near : ∀ᶠ T in atTop, c T ≠ 0 ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖wave P one z z' w T x - c T * mode (2 * l + 1) x‖ ≤ ‖c T‖ * (G * v T) := by
    filter_upwards [eventually_ge_atTop S₁, eventually_ge_atTop S₂, eventually_gt_atTop T₀,
      eventually_gt_atTop 0, hv.pos, (lim N).eventually (gt_mem_nhds one_pos),
      hv.lim.eventually (gt_mem_nhds one_pos)] with T i1 i2 i3 i4 vT vN v1
    obtain ⟨k1, k2, b1, b2, b3, b4, -⟩ := hgeo T i1
    obtain ⟨-, -, fr⟩ := hfr T i2
    have hS := mom_zero_pos hB.abs_right a T
    set S := mom (posHalf P) a 0 T with hSd
    set k := halfGap (posHalf P) (negHalf P) a T with hk
    set d := middle (posHalf P) (negHalf P) a T with hdd
    set b := half z w T with hbd
    have hk0 : 0 < k := by linarith
    have b0 : 0 < b := lt_of_lt_of_le (by positivity) b1
    have hdK := abs_middle_le hP hB T
    have cn : ‖c T‖ = 2 * S := by
      simp only [hc]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hS.le,
        Real.norm_eq_abs (Real.sin _), hsin, Complex.norm_ofNat, mul_one]
    refine ⟨norm_pos_iff.mp (by rw [cn]; positivity), fun x hx ↦ ?_⟩
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    -- the geometry
    have m1 : |mid z w T - a T| ≤ C * v T := by
      have e : mid z w T - a T = (z T - (a T + (height l / k : ℝ) * Complex.I)).re := by
        rw [mid, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.I_re]; simp [hw]
      rw [e]
      exact (Complex.abs_re_le_norm _).trans (t.near T i3)
    have m2 : |rePart z' T + d| ≤ C * v T := by
      have q := (Complex.abs_re_le_norm _).trans (t.speed T i3)
      rwa [Complex.add_re, Complex.ofReal_re] at q
    have m3 : |imPart z' T| ≤ C * v T := by
      have q := (Complex.abs_im_le_norm _).trans (t.speed T i3)
      rwa [Complex.add_im, Complex.ofReal_im, add_zero] at q
    set u : ℂ := ((mid z w T - a T : ℝ) : ℂ) + ((b * x : ℝ) : ℂ) * Complex.I with hu
    have hbx : |b * x| ≤ b := by
      rw [abs_mul, abs_of_pos b0]; exact mul_le_of_le_one_right b0.le hx1
    have hCv : C * v T ≤ 1 := b4
    have un : ‖u‖ ≤ U := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, hU]
      linarith
    have ep : point (mid z w) (half z w) T x = a T + u := by
      rw [point, hu]; push_cast; ring
    set s : ℂ := (((b * imPart z' T * x ^ 2 / 2 - d * (mid z w T - a T) : ℝ)) : ℂ) -
      (((rePart z' T + d) * (b * x) : ℝ) : ℂ) * Complex.I with hs
    -- the transform on the segment
    have ew : wave P one z z' w T x = S * Complex.exp (-s) * frame (posHalf P) (negHalf P) a T 0 u := by
      rw [wave, seg, tr_one, ep, (hP.deriv_heat hB i4 u).1]
      have e1 : Complex.exp (-gauge (half z w) (imPart z') (rePart z') T x) * Complex.exp (d * u) =
          Complex.exp (-s) := by
        rw [← Complex.exp_add]
        congr 1
        rw [gauge, hu, hs]
        push_cast
        ring
      rw [← e1]; ring
    have sn : ‖s‖ ≤ N * v T := by
      rw [hs]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have q1 : |b * imPart z' T * x ^ 2 / 2| ≤ 4 * height l / K * (C * v T) / 2 := by
        rw [abs_div, abs_two, abs_mul, abs_mul, abs_of_pos b0, abs_of_nonneg (sq_nonneg x)]
        have : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx1
        calc _ ≤ 4 * height l / K * (C * v T) * 1 / 2 := by gcongr
          _ = _ := by ring
      have q2 : |d * (mid z w T - a T)| ≤ K * (C * v T) := by
        rw [abs_mul]; exact mul_le_mul hdK m1 (abs_nonneg _) hK.le
      have q3 : |(rePart z' T + d) * (b * x)| ≤ C * v T * b := by
        rw [abs_mul]; exact mul_le_mul m2 hbx (abs_nonneg _) (by positivity)
      have q4 : C * v T * b ≤ C * v T * (4 * height l / K) :=
        mul_le_mul_of_nonneg_left b2 (by positivity)
      have q5 := abs_sub (b * imPart z' T * x ^ 2 / 2) (d * (mid z w T - a T))
      have q6 : N * v T = K * (C * v T) + 2 * (4 * height l / K * (C * v T)) := by rw [hN]; ring
      have q7 : 0 ≤ 4 * height l / K * (C * v T) := by positivity
      rw [q6]
      linarith
    have ku : ‖(k : ℂ) * u‖ ≤ E := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le, hE]
      have := mul_le_mul k2 un (norm_nonneg _) (by positivity)
      linarith
    have hxn : ‖((height l * x : ℝ) : ℂ) * Complex.I‖ ≤ E := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
      have := mul_le_of_le_one_right hh.le hx1
      have : 0 ≤ 2 * K * U := by positivity
      linarith
    have f1 := fr 0 u (by simp) un
    -- the hyperbolic cosine is the cosine up to the variances
    have f2 : ‖Complex.cosh (k * u) - Real.cos (height l * x)‖ ≤
        Real.exp E * ((2 * K * C + 2 * K * (2 * C)) * v T) := by
      rw [Complex.ofReal_cos, ← Complex.cosh_mul_I]
      refine (norm_cosh_sub_cosh_le ku hxn).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have e : (k : ℂ) * u - ((height l * x : ℝ) : ℂ) * Complex.I =
          ((k * (mid z w T - a T) : ℝ) : ℂ) + ((k * (b - height l / k) * x : ℝ) : ℂ) * Complex.I := by
        have e2 : k * (b - height l / k) * x = k * (b * x) - height l * x := by field_simp
        rw [e2, hu]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hk0]
      have q1 := mul_le_mul k2 m1 (abs_nonneg _) (by positivity)
      have q2 := mul_le_mul k2 b3 (abs_nonneg _) (by positivity)
      have q3 := mul_le_of_le_one_right (by positivity : 0 ≤ k * |b - height l / k|) hx1
      linarith
    have f3 : ‖frame (posHalf P) (negHalf P) a T 0 u‖ ≤ 2 * Real.exp E + D := by
      have q1 := norm_le_norm_add_norm_sub' (frame (posHalf P) (negHalf P) a T 0 u)
        (2 * Complex.cosh (k * u))
      have q2 : ‖2 * Complex.cosh (k * u)‖ ≤ 2 * Real.exp E := by
        rw [norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left ((norm_cosh_le _).trans (Real.exp_le_exp.mpr ku)) two_pos.le
      have q3 : D * v T ≤ D := mul_le_of_le_one_right hD v1.le
      linarith
    have f4 : ‖Complex.exp (-s) - 1‖ ≤ 2 * (N * v T) := by
      have q := Complex.norm_exp_sub_one_le (x := -s) (by rw [norm_neg]; linarith)
      rw [norm_neg] at q
      linarith
    have e : wave P one z z' w T x - c T * mode (2 * l + 1) x =
        S * ((Complex.exp (-s) - 1) * frame (posHalf P) (negHalf P) a T 0 u +
          (frame (posHalf P) (negHalf P) a T 0 u - 2 * Complex.cosh (k * u)) +
          2 * (Complex.cosh (k * u) - Real.cos (height l * x))) := by
      rw [ew, cos_mode, hc]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.le, cn]
    have q1 := norm_add₃_le (a := (Complex.exp (-s) - 1) * frame (posHalf P) (negHalf P) a T 0 u)
      (b := frame (posHalf P) (negHalf P) a T 0 u - 2 * Complex.cosh (k * u))
      (c := 2 * (Complex.cosh (k * u) - Real.cos (height l * x)))
    have q2 : ‖(Complex.exp (-s) - 1) * frame (posHalf P) (negHalf P) a T 0 u‖ ≤
        2 * (N * v T) * (2 * Real.exp E + D) := by
      rw [norm_mul]; exact mul_le_mul f4 f3 (norm_nonneg _) (by positivity)
    have q3 : ‖2 * (Complex.cosh (k * u) - Real.cos (height l * x))‖ ≤
        2 * (Real.exp E * ((2 * K * C + 2 * K * (2 * C)) * v T)) := by
      rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left f2 two_pos.le
    have q4 : 0 ≤ D * v T := by positivity
    have q5 : 0 ≤ N * v T * D := by positivity
    have q6 : 2 * (G * v T) = 2 * (N * v T) * (2 * Real.exp E + D) + D * v T +
        2 * (Real.exp E * ((2 * K * C + 2 * K * (2 * C)) * v T)) + D * v T + 2 * (N * v T * D) := by
      rw [hG]; ring
    have q7 : 2 * S * (G * v T) = S * (2 * (G * v T)) := by ring
    rw [q7]
    refine mul_le_mul_of_nonneg_left (q1.trans ?_) hS.le
    rw [q6]
    linarith
  obtain ⟨w1, w2⟩ := wins_of_near (V := wave P one z z' w) (c := c) (ε := fun T ↦ G * v T)
    (j := 2 * l + 1) (by omega) (Eventually.of_forall fun T ↦ wave_continuous hd T)
    (near.mono fun _ h ↦ h.1) (lim G) (near.mono fun _ h ↦ h.2)
  exact ⟨hP, hB, hv, h, hd, fun T hT ↦ by rw [tr_one, hw]; simpa using h0 T hT, by omega, le_rfl, w1, w2⟩

section pair
variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}
  {a a' b b' u : ℝ → ℝ} {C T₂ : ℝ}

/-- **Both functions at a common zero**: the difference with a lower mode, and the law itself. -/
theorem Pair.won (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R) (hal : ¬ Alone P K) {l : ℕ}
    {z y : ℝ → ℂ} {C₀ T₀ : ℝ} (hc : Symm.Common P R a b l l z y C₀ T₀) :
    ∃ (z' z'' w w' : ℝ → ℂ) (C₁ T₁ : ℝ) (j : ℕ), j < 2 * l + 1 ∧
      Won P K a a' l z z' z'' w w' C₁ T₁ volume (tails P R) K j ∧
      Won P K a a' l z z' z'' (fun _ ↦ 0) (fun _ ↦ 0) C₁ T₁ P one K (2 * l + 1) := by
  obtain ⟨z', z'', w, w', C₁, T₁, hf, hT₁, h0⟩ := h.fine hne hal hc
  have slow := slow_spread h.endP h.balP hal
  obtain ⟨S₀, hS₀, -, bs, bl, -, bb⟩ := h.both
  have t := hf.track.up (T₁ := max T₁ S₀) (le_max_left _ _)
    (fun T hT ↦ (bb T ((le_max_right _ _).trans_lt hT)).2) (bs.mono (le_max_right _ _)) bl
  obtain ⟨j, Ω, c, C₂, S₁, hj, hjl, -, -, hw, hs⟩ := h.rival hne t
    fun T hT ↦ h0 T ((le_max_left _ _).trans_lt hT)
  refine ⟨z', z'', w, w', C₁, T₁, j, hjl, ⟨h.endP, h.balP, slow, hf,
    tails_dens h.endP.pos.le h.endP.bound h.endR.bound, h0, hj, hjl.le, ?_, hw⟩,
    hf.plain.own h.endP h.balP slow fun T hT ↦ hc.left.zero T (hT₁.trans hT.le)⟩
  filter_upwards [eventually_ge_atTop S₁] with T hT using (hs T hT).2.1

end pair

end MMSE.Two
