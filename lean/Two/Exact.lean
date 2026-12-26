import Two.Quiet

/-! Exponential closeness of the common zeros: the zeros of the two laws and the zeros of the
difference agree up to an exponentially small error, together with their velocities. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The distance to a simple zero. -/
theorem root_dist {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z y : ℂ} {M c : ℝ}
    (hM : ∀ s, ‖s - z‖ ≤ 3 → ‖f s‖ ≤ M) (h0 : f z = 0) (hd : c ≤ ‖deriv f z‖) (h1 : ‖y - z‖ ≤ 1)
    (h2 : M * ‖y - z‖ ≤ c / 2) : c / 2 * ‖y - z‖ ≤ ‖f y‖ := by
  have hf' : Differentiable ℂ (deriv f) := fun s ↦ (hf.analyticAt s).deriv.differentiableAt
  have tri {s t : ℂ} {r : ℝ} (hs : ‖s - z‖ ≤ r) (ht : t ∈ sphere s 1) : ‖t - z‖ ≤ r + 1 := by
    rw [mem_sphere, dist_eq_norm] at ht
    have e : t - z = (t - s) + (s - z) := by ring
    rw [e]; linarith [norm_add_le (t - s) (s - z)]
  have d1 (s : ℂ) (hs : ‖s - z‖ ≤ 2) : ‖deriv f s‖ ≤ M := by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) one_pos hf.diffContOnCl
      (C := M) fun t ht ↦ hM t ((tri hs ht).trans (by norm_num))
    simpa using this
  have d2 (s : ℂ) (hs : ‖s - z‖ ≤ 1) : ‖deriv (deriv f) s‖ ≤ M := by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) one_pos hf'.diffContOnCl
      (C := M) fun t ht ↦ d1 t ((tri hs ht).trans (by norm_num))
    simpa using this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (by simp))
  have lip (s : ℂ) (hs : ‖s - z‖ ≤ 1) : ‖deriv f s - deriv f z‖ ≤ M * ‖s - z‖ :=
    (convex_closedBall z 1).norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hf' t)
      (fun t ht ↦ d2 t (by rwa [mem_closedBall, dist_eq_norm] at ht)) (mem_closedBall_self zero_le_one)
      (by rwa [mem_closedBall, dist_eq_norm])
  have hg (s : ℂ) : HasDerivAt (fun s ↦ f s - deriv f z * s) (deriv f s - deriv f z) s := by
    simpa using (hf s).hasDerivAt.sub ((hasDerivAt_id s).const_mul (deriv f z))
  have h3 := (convex_closedBall z ‖y - z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ f s - deriv f z * s) (C := M * ‖y - z‖) (fun t _ ↦ (hg t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm] at ht
      exact (lip t (ht.trans h1)).trans (mul_le_mul_of_nonneg_left ht hM0))
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  beta_reduce at h3
  rw [h0] at h3
  have e : deriv f z * (y - z) = f y - (f y - deriv f z * y - (0 - deriv f z * z)) := by ring
  have h4 : ‖deriv f z‖ * ‖y - z‖ ≤ ‖f y‖ + M * ‖y - z‖ * ‖y - z‖ := by
    rw [← norm_mul, e]
    exact (norm_sub_le _ _).trans (add_le_add_right h3 _)
  have h5 := mul_le_mul_of_nonneg_right hd (norm_nonneg (y - z))
  have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - z))
  linarith

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K C T₂ : ℝ}
  {a a' b b' u g : ℝ → ℝ} {l : ℕ} {j : ℤ} {z y z' z'' w w' : ℝ → ℂ} {C₀ T₀ : ℝ}

omit [IsProbabilityMeasure R] in
/-- The derivative at a zero is as large as the mass. -/
theorem deriv_size (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) : ∃ c T₁, 0 < c ∧ 1 ≤ T₁ ∧ T₀ ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      c * mom (posHalf P) a 0 T ≤ ‖deriv (heat P T) (z T)‖ := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  have q1 : Tendsto (fun T ↦ C₀ * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using hB.tendsto_spread.const_mul C₀
  have q2 : Tendsto (fun T ↦ ‖phase (posHalf P) (negHalf P) a j T‖) atTop (𝓝 1) := by
    have h2 := ((hB.tendsto_norm_phase j).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).add_const 1
    rw [mul_zero, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
    ring
  obtain ⟨S, hS⟩ := eventually_atTop.mp ((q1.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 4 by norm_num))).and ((q2.eventually (lt_mem_nhds
      (show (3 / 4 : ℝ) < 1 by norm_num))).and ((hB.tendsto_halfGap.eventually (lt_mem_nhds
        (show K / 2 < K by linarith))).and (hB.tendsto_shift_div.abs.eventually
          (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))))))
  refine ⟨K / 2 * Real.exp (-2), max S (max T₀ 1), by positivity,
    (le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _),
    fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨i1, i2, i3⟩ := hT
  obtain ⟨h1, h2, h3, h4⟩ := hS T i1
  have hT0 : 0 < T := by linarith
  rw [abs_div, abs_of_pos hT0, div_lt_one hT0] at h4
  obtain ⟨e, he, hw⟩ := hz.weight T i2
  have hm := mom_zero_pos hB.abs_right a T
  set s := mom (posHalf P) a 0 T with hs
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  set E := Real.exp (a T ^ 2 / (2 * T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hbig : K * s * E ≤ bigB (posHalf P) (negHalf P) a T := by
    rw [bigB, ← hs, ← hk, ← hE]
    have : K * s * E ≤ 2 * k * s * E := by gcongr; linarith
    linarith
  have hB0 : 0 < bigB (posHalf P) (negHalf P) a T := lt_of_lt_of_le (by positivity) hbig
  have low : K * s * E / 2 ≤ ‖weight P T (z T)‖ := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB0]
    have h5 : 1 / 2 ≤ ‖phase (posHalf P) (negHalf P) a j T + e‖ := by
      have h6 := norm_sub_le (phase (posHalf P) (negHalf P) a j T + e) e
      rw [add_sub_cancel_right] at h6
      linarith
    calc _ = K * s * E * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hbig h5 (by norm_num) hB0.le
  have hre : |(z T).re - a T| ≤ 1 := by
    have h5 := (Complex.abs_re_le_norm _).trans (hz.near T i2)
    have h6 : (z T - (a T + (height j / k : ℝ) * Complex.I)).re = (z T).re - a T := by simp
    rw [h6] at h5
    linarith
  have up : ‖Complex.exp (z T ^ 2 / (2 * T))‖ ≤ E * Real.exp 2 := by
    rw [Complex.norm_exp, hE, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 : (z T ^ 2 / (2 * T)).re = ((z T).re ^ 2 - (z T).im ^ 2) / (2 * T) := by
      have : (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.div_ofReal_re, sq, Complex.mul_re]
      ring
    rw [h5, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    have h6 : (z T).re ^ 2 = a T ^ 2 + 2 * (a T * ((z T).re - a T)) + ((z T).re - a T) ^ 2 := by ring
    have h7 : a T * ((z T).re - a T) ≤ T * 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul h4.le hre (abs_nonneg _) hT0.le
    have h8 : ((z T).re - a T) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hre
    nlinarith [sq_nonneg (z T).im]
  rw [weight, norm_mul] at low
  have h5 := low.trans (mul_le_mul_of_nonneg_right up (norm_nonneg _))
  have h6 : K / 2 * s ≤ Real.exp 2 * ‖deriv (heat P T) (z T)‖ := by
    refine le_of_mul_le_mul_left ?_ hE0
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-2)).le
  have h8 : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc (Real.exp (-2)) (Real.exp 2), h8, one_mul] at h7
  linarith

/-- A power of the time is absorbed by the exponential. -/
theorem time_exp {c T : ℝ} (hc : 0 < c) :
    T * Real.exp (-(c * T)) ≤ 2 / c * Real.exp (-(c / 2 * T)) := by
  have h1 : c / 2 * T ≤ Real.exp (c / 2 * T) := by linarith [Real.add_one_le_exp (c / 2 * T)]
  have h2 : Real.exp (-(c * T)) = Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (c / 2 * T) * Real.exp (-(c / 2 * T)) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c / 2 * T))).le
  rw [h3] at h4
  have h5 : T * Real.exp (-(c / 2 * T)) ≤ 2 / c := by
    rw [le_div_iff₀ hc]; linarith
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le

/-- The derivative of the transform in space. -/
theorem trans_deriv {f : ℝ → ℝ} (hd : Dens volume f K) (hs : ∀ x, K < |x| → f x = 0) (T : ℝ)
    (ζ : ℂ) : deriv (trans f T) ζ = tr volume (pw 1 f) T ζ := by
  have h1 := hd.hasDerivAt (τ := fun _ ↦ T) (τ' := fun _ ↦ 0) (γ := fun t ↦ ζ + t) (γ' := fun _ ↦ 1)
    (s₀ := -1) (s := 0) (by norm_num) (fun t _ ↦ hasDerivAt_const t T)
    (fun t _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add ζ)
    continuousOn_const continuousOn_const
  have h2 : HasDerivAt (fun s : ℂ ↦ trans f T (ζ + s)) (deriv (trans f T) ζ) ((0 : ℝ) : ℂ) := by
    have h3 := (trans_differentiable hd.int hs hd.nonneg T (ζ + ((0 : ℝ) : ℂ))).hasDerivAt
    have h4 := h3.comp_const_add ζ ((0 : ℝ) : ℂ)
    simpa using h4
  have h5 := h2.comp_ofReal.unique h1
  simpa using h5

/-- **The transforms of the two laws are exponentially close.** -/
theorem Pair.meet (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R)
    (t : Track P a l z z' z'' w w' (both₂ P R a b u) C₀ T₀)
    (h0 : ∀ T, T₀ < T → tr volume (tails P R) T (z T + w T) = 0) {U : ℝ} (hU : 0 ≤ U) :
    ∃ c D T₁, 0 < c ∧ 0 ≤ D ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → ∀ ζ : ℂ, ‖ζ - a T‖ ≤ U →
      ‖heat P T ζ - heat R T ζ‖ ≤ D * Real.exp (-(c * T)) * mom (posHalf P) a 0 T := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have hK := h.endP.pos
  obtain ⟨c, D, S, hc, hD, hS, hh⟩ := h.hush hne t h0 (U := U + 1) (by linarith)
  obtain ⟨S', hS'⟩ := eventually_atTop.mp (h.balP.tendsto_shift_div.abs.eventually
    (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp)))
  have hd := tails_dens hK.le h.endP.bound h.endR.bound
  have hout := tails_out h.endP.bound h.endR.bound
  refine ⟨c / 2, (2 + U) * D * (2 / c), max S S', by positivity, by positivity,
    hS.trans (le_max_left _ _), fun T hT ζ hζ ↦ ?_⟩
  have hT1 := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have ha := hS' T ((le_max_right _ _).trans hT)
  rw [abs_div, abs_of_pos hT0, div_lt_one hT0] at ha
  have hm := mom_zero_pos h.balP.abs_right a T
  set s := mom (posHalf P) a 0 T
  set B := D * Real.exp (-(c * T)) * s with hB
  have hB0 : 0 ≤ B := by positivity
  have b1 := hh T hT1 ζ (by linarith)
  have b2 : ‖tr volume (pw 1 (tails P R)) T ζ‖ ≤ B := by
    rw [← trans_deriv hd hout]
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := ζ) one_pos
      (trans_differentiable hd.int hout hK.le T).diffContOnCl (C := B) fun t ht ↦ hh T hT1 t (by
        rw [mem_sphere, dist_eq_norm] at ht
        have e : t - a T = (t - ζ) + (ζ - a T) := by ring
        rw [e]; linarith [norm_add_le (t - ζ) (ζ - a T)])
    simpa using this
  have b3 : ‖ζ‖ ≤ (1 + U) * T := by
    have e : ζ = (ζ - a T) + a T := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  rw [heat_sub hK.le h.endP.bound h.endR.bound]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  have b4 := mul_le_mul_of_nonneg_left b2 hT0.le
  have b5 := mul_le_mul b3 b1 (norm_nonneg _) (by positivity)
  have b6 := mul_le_mul_of_nonneg_left (time_exp (T := T) hc) (by positivity : 0 ≤ (2 + U) * D * s)
  calc _ ≤ T * B + (1 + U) * T * B := add_le_add b4 b5
    _ = (2 + U) * D * s * (T * Real.exp (-(c * T))) := by rw [hB]; ring
    _ ≤ _ := b6
    _ = _ := by ring

omit [IsProbabilityMeasure R] in
/-- A zero converges to its place relative to the balance point. -/
theorem follows_lim (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) :
    Tendsto (fun T ↦ z T - a T) atTop (𝓝 ((height j / K : ℝ) * Complex.I)) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  have h1 : Tendsto (fun T ↦ z T - (a T + (height j / halfGap (posHalf P) (negHalf P) a T : ℝ) *
      Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T ↦ C₀ * spread (posHalf P) (negHalf P) a T) ?_ ?_
    · filter_upwards [eventually_ge_atTop T₀] with T hT using hz.near T hT
    · simpa using hB.tendsto_spread.const_mul C₀
  have h2 : Tendsto (fun T ↦ ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 ((height j / K : ℝ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.div hB.tendsto_halfGap hK.ne')).mul_const _
  have h3 := h1.add h2
  rw [zero_add] at h3
  exact h3.congr fun T ↦ by ring

/-- **Common zeros are exponentially close.** -/
theorem Pair.zeros (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R)
    (t : Track P a l z z' z'' w w' (both₂ P R a b u) C₀ T₀)
    (h0 : ∀ T, T₀ < T → tr volume (tails P R) T (z T + w T) = 0) {ζ η : ℝ → ℂ} {C₁ S₀ : ℝ}
    (hc : Symm.Common P R a b j j ζ η C₁ S₀) : ∃ c D T₁, 0 < c ∧ 0 ≤ D ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      ‖ζ T - η T‖ ≤ D * Real.exp (-(c * T)) := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have hK := h.endP.pos
  have l1 := follows_lim h.endP h.balP hc.left
  have l2 := follows_lim h.endR h.balR hc.right
  have l3 : Tendsto (fun T ↦ ((a T - b T : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T ↦ T * u T) ?_ h.lim
    filter_upwards [eventually_gt_atTop T₂] with T hT
    rw [Complex.norm_real]; exact (h.shift T hT).2
  have l4 : Tendsto (fun T ↦ η T - ζ T) atTop (𝓝 0) := by
    have := (l2.sub l1).sub l3
    rw [sub_self, sub_zero] at this
    exact this.congr fun T ↦ by push_cast; ring
  set U := ‖((height j / K : ℝ) : ℂ) * Complex.I‖ + 1 with hU
  have hU0 : 0 ≤ U := by positivity
  obtain ⟨c, D, S₁, hc0, hD, hS₁, hm⟩ := h.meet hne t h0 (U := U + 1) (by linarith)
  obtain ⟨c₁, S₂, hc₁, hS₂, h2S, hder⟩ := deriv_size h.endP h.balP hc.left
  obtain ⟨M, S₃, hM, hS₃, hsz⟩ := heat_size h.endP h.balP (U + 3)
  have l5 : Tendsto (fun T ↦ M * ‖η T - ζ T‖) atTop (𝓝 0) := by simpa using l4.norm.const_mul M
  obtain ⟨S₄, hS₄⟩ := eventually_atTop.mp ((l5.eventually (gt_mem_nhds
    (show 0 < c₁ / 2 by positivity))).and ((l4.norm.eventually (gt_mem_nhds
      (show ‖(0 : ℂ)‖ < 1 by simp))).and (l1.norm.eventually (gt_mem_nhds (lt_add_one _)))))
  refine ⟨c, D * (2 / c₁), max (max S₁ S₂) (max S₃ (max S₄ S₀)), hc0, by positivity,
    hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3, i4, i5⟩ := hT
  obtain ⟨p1, p2, p3⟩ := hS₄ T i4
  have hs := mom_zero_pos h.balP.abs_right a T
  set s := mom (posHalf P) a 0 T with hsd
  have hfd : Differentiable ℂ (heat P T) := fun x ↦
    (Symm.heat_deriv (Symm.compact_of_bound h.endP.bound) T x).differentiableAt
  have q1 := root_dist hfd (z := ζ T) (y := η T) (M := M * s) (c := c₁ * s) (fun x hx ↦ by
    have h1 := hsz T i3 (x - a T) (by
      have e : x - a T = (x - ζ T) + (ζ T - a T) := by ring
      rw [e]; linarith [norm_add_le (x - ζ T) (ζ T - a T)])
    rwa [add_sub_cancel] at h1) (hc.left.zero T i5) (hder T i2) p2.le (by nlinarith)
  have q2 := hm T i1 (η T) (by
    have e : η T - a T = (η T - ζ T) + (ζ T - a T) := by ring
    rw [e]; linarith [norm_add_le (η T - ζ T) (ζ T - a T)])
  rw [hc.right.zero T i5, sub_zero] at q2
  have q3 : s * (c₁ / 2 * ‖η T - ζ T‖) ≤ s * (D * Real.exp (-(c * T))) := by linarith
  have q4 := le_of_mul_le_mul_left q3 hs
  rw [norm_sub_rev]
  have q5 : ‖η T - ζ T‖ = 2 / c₁ * (c₁ / 2 * ‖η T - ζ T‖) := by field_simp
  rw [q5]
  refine (mul_le_mul_of_nonneg_left q4 (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The corrections are exponentially small**, together with their velocities. -/
theorem tied_small {ζ η w w' : ℝ → ℂ} {S c D S₁ : ℝ} (ht : Tied ζ η w S)
    (hw : ∀ T, S < T → HasDerivAt w (w' T) T) (hc : 0 < c) (hD : 0 ≤ D)
    (h : ∀ T, S₁ ≤ T → ‖ζ T - η T‖ ≤ D * Real.exp (-(c * T))) : ∃ c₁ D₁ T₁, 0 < c₁ ∧ 0 ≤ D₁ ∧
      1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → ‖w T‖ ≤ D₁ * Real.exp (-(c₁ * T)) ∧
        ‖w' T‖ ≤ D₁ * Real.exp (-(c₁ * T)) := by
  set A := (2 * D + 1) * Real.exp c with hA
  have hA0 : 0 < A := by positivity
  have lim : Tendsto (fun T ↦ A * Real.exp (-(c * T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T ↦ -(c * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds one_pos))
  refine ⟨c / 2, 2 * D + 8 * √A, max (max (S + 2) (S₁ + 1)) (max S₂ 1), by positivity, by positivity,
    (le_max_right _ _).trans (le_max_right _ _), fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := hT
  have hcT : 0 ≤ c / 2 * T := by positivity
  have small (s : ℝ) (hs : |s| ≤ 1) : ‖w (T + s / 2)‖ ≤ A * Real.exp (-(c * T)) := by
    have hs' := abs_le.mp hs
    have h1 := (ht (T + s / 2) (by linarith)).1
    have h2 := h (T + s / 2) (by linarith)
    have h3 : Real.exp (-(c * (T + s / 2))) ≤ Real.exp c * Real.exp (-(c * T)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * D)
    have h5 : 0 ≤ Real.exp c * Real.exp (-(c * T)) := by positivity
    rw [hA]
    linarith
  have half : Real.exp (-(c * T)) = Real.exp (-(c / 2 * T)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he0 := Real.exp_pos (-(c / 2 * T))
  constructor
  · have h1 := (ht T (by linarith)).1
    have h2 := h T (by linarith)
    have h3 : Real.exp (-(c * T)) ≤ Real.exp (-(c / 2 * T)) := Real.exp_le_exp.mpr (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * D)
    have h5 : 0 ≤ 8 * √A * Real.exp (-(c / 2 * T)) := by positivity
    linarith
  · obtain ⟨-, W, hW, hW1, hWr⟩ := ht T (by linarith)
    set m := A * Real.exp (-(c * T)) with hm
    have hm0 : 0 < m := by positivity
    have inb {s : ℂ} (hs : ‖s‖ ≤ 1) : s / 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]; linarith
    have h1 (s : ℂ) (hs : ‖s‖ ≤ 1 / 4) : ‖W (s / 2)‖ ≤ √(m * 1) := by
      refine small_disc (f := fun s ↦ W (s / 2)) (fun s hs ↦ ?_) (fun s hs ↦ hW1 _ (inb hs)) hm0
        (hS₂ T i3).le (fun x hx ↦ ?_) hs
      · exact ((hW.differentiableAt (isOpen_ball.mem_nhds (inb hs)))).comp s (by fun_prop)
      · have e : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
        beta_reduce
        rw [e, hWr (x / 2) (by rw [abs_div, abs_two]; linarith)]
        exact small x hx
    have h2 : ‖deriv W 0‖ ≤ √(m * 1) / (1 / 8) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
        ((hW.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball le_rfl) fun s hs ↦ ?_
      have h3 := h1 (2 * s) (by
        rw [mem_sphere_zero_iff_norm] at hs
        rw [norm_mul, Complex.norm_ofNat, hs]; norm_num)
      rwa [mul_div_cancel_left₀ _ (two_ne_zero)] at h3
    have h3 : w' T = deriv W 0 := by
      have d1 := (((hW.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))).hasDerivAt)
      have d2 : HasDerivAt (fun s : ℝ ↦ W s) (deriv W 0) 0 := by
        have : HasDerivAt W (deriv W 0) ((0 : ℝ) : ℂ) := by rwa [Complex.ofReal_zero]
        exact this.comp_ofReal
      have d3 : HasDerivAt (fun s : ℝ ↦ w (T + s)) (w' T) 0 := by
        have h4 := hw T (by linarith)
        have h5 : HasDerivAt w (w' T) (T + 0) := by rwa [add_zero]
        exact h5.comp_const_add T 0
      refine d3.unique (d2.congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < 1 by simp)] with s hs
      exact (hWr s hs).symm
    have h4 : √(m * 1) = √A * Real.exp (-(c / 2 * T)) := by
      rw [mul_one, hm, half, Real.sqrt_mul hA0.le, Real.sqrt_sq he0.le]
    rw [h3]
    rw [h4] at h2
    have h5 : 0 ≤ 2 * D * Real.exp (-(c / 2 * T)) := by positivity
    linarith

end MMSE.Two
