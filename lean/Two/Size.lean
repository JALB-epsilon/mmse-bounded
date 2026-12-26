import Two.Speed

/-! The transform of the difference is smaller than the transforms of the laws by a factor `1 / T`
on bounded discs about the balance point. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P R : Measure ℝ} {K C T₂ : ℝ} {a a' b b' u : ℝ → ℝ}

/-- Two laws with close parameters. -/
structure Pair (P R : Measure ℝ) (K : ℝ) (a a' b b' : ℝ → ℝ) (C T₂ : ℝ) (u : ℝ → ℝ) : Prop where
  endP : Ends P K
  endR : Ends R K
  balP : Balance (posHalf P) (negHalf P) K 0 a a'
  balR : Balance (posHalf R) (negHalf R) K 0 b b'
  nonneg : 0 ≤ C
  gap : ∀ T, T₂ ≤ T → |halfGap (posHalf P) (negHalf P) a T - halfGap (posHalf R) (negHalf R) b T| ≤
    C * total P R a b T
  slope : ∀ T, T₂ ≤ T → |Balance.slope (posHalf P) (negHalf P) a T -
    Balance.slope (posHalf R) (negHalf R) b T| ≤ C * total P R a b T
  size : ∀ T, T₂ ≤ T → |Real.log (bigB (posHalf P) (negHalf P) a T) -
    Real.log (bigB (posHalf R) (negHalf R) b T)| ≤ C * total P R a b T
  shift : ∀ T, T₂ < T → 0 ≤ u T ∧ |a T - b T| ≤ T * u T
  lim : Tendsto (fun T ↦ T * u T) atTop (𝓝 0)
  sum : Summed u T₂
  cont : ContinuousOn u (Ioi T₂)

theorem Pair.total_nonneg (h : Pair P R K a a' b b' C T₂ u) [IsFiniteMeasure P] [IsFiniteMeasure R]
    (T : ℝ) : 0 ≤ total P R a b T := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have := h.endR.halves.neZero_right
  have := h.endR.halves.neZero_left
  exact add_nonneg (h.balP.spread_nonneg T) (h.balR.spread_nonneg T)

theorem Pair.total_lim (h : Pair P R K a a' b b' C T₂ u) [IsFiniteMeasure P] [IsFiniteMeasure R] :
    Tendsto (total P R a b) atTop (𝓝 0) := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have := h.endR.halves.neZero_right
  have := h.endR.halves.neZero_left
  simpa using h.balP.tendsto_spread.add h.balR.tendsto_spread

theorem Pair.near (h : Pair P R K a a' b b' C T₂ u) : ∀ᶠ T in atTop, |a T - b T| ≤ 1 := by
  filter_upwards [h.lim.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop T₂] with T h1 h2
  exact (h.shift T h2).2.trans h1.le

theorem norm_cosh_le (x : ℂ) : ‖Complex.cosh x‖ ≤ Real.exp ‖x‖ := by
  have h1 := Complex.norm_exp_le_exp_norm x
  have h2 := Complex.norm_exp_le_exp_norm (-x)
  rw [norm_neg] at h2
  rw [Complex.cosh, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith)

/-- The size of the transform of a law. -/
theorem heat_size [IsFiniteMeasure P] (hP : Ends P K)
    (h : Balance (posHalf P) (negHalf P) K 0 a a') (U : ℝ) : ∃ C T₁, 0 ≤ C ∧ 1 ≤ T₁ ∧
      ∀ T, T₁ ≤ T → ∀ w : ℂ, ‖w‖ ≤ U → ‖heat P T (a T + w)‖ ≤ C * mom (posHalf P) a 0 T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := h.pos
  obtain ⟨C₁, S₁, hC₁, -, f1⟩ := h.frame_near U 1
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp
    (h.tendsto_spread.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨Real.exp (K * U) * (2 * Real.exp (2 * K * U) + C₁), max (max S₁ S₂) 1, by positivity,
    le_max_right _ _, fun T hT w hw ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3⟩ := hT
  obtain ⟨k1, k2, g1⟩ := f1 T i1
  have hv := (hS₂ T i2).le
  have hS := mom_zero_pos h.abs_right a T
  set d := middle (posHalf P) (negHalf P) a T with hd
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  have hk0 : 0 < k := by linarith
  have hdK : |d| ≤ K := by
    have m1 := abs_le.mp (abs_mean_le h.abs_right a T)
    have m2 := abs_le.mp (abs_mean_le h.abs_left a T)
    rw [hd, middle, abs_le]
    constructor <;> linarith
  have h1 : ‖Complex.exp (d * w)‖ ≤ Real.exp (K * U) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hdK hw (norm_nonneg _) hK.le
  have h2 : ‖frame (posHalf P) (negHalf P) a T 0 w‖ ≤ 2 * Real.exp (2 * K * U) + C₁ := by
    have h3 := g1 0 w (by simp) hw
    have h4 := norm_le_norm_add_norm_sub' (frame (posHalf P) (negHalf P) a T 0 w)
      (2 * Complex.cosh (k * w))
    have h5 : ‖2 * Complex.cosh (k * w)‖ ≤ 2 * Real.exp (2 * K * U) := by
      rw [norm_mul, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((norm_cosh_le _).trans (Real.exp_le_exp.mpr ?_)) two_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
      exact mul_le_mul k2 hw (norm_nonneg _) (by positivity)
    have h6 : C₁ * spread (posHalf P) (negHalf P) a T ≤ C₁ := mul_le_of_le_one_right hC₁ hv
    linarith
  rw [(hP.deriv_heat h (by linarith) w).1, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hS.le]
  calc _ ≤ mom (posHalf P) a 0 T * Real.exp (K * U) * (2 * Real.exp (2 * K * U) + C₁) := by gcongr
    _ = _ := by ring

/-- The total masses are comparable. -/
theorem Pair.mass (h : Pair P R K a a' b b' C T₂ u) [IsFiniteMeasure P] [IsFiniteMeasure R] :
    ∃ T₁, ∀ T, T₁ ≤ T → mom (posHalf R) b 0 T ≤ 4 * Real.exp 2 * mom (posHalf P) a 0 T := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have := h.endR.halves.neZero_right
  have := h.endR.halves.neZero_left
  have hK := h.balP.pos
  obtain ⟨D₁, S₁, -, -, -, r1⟩ := rates h.balP
  obtain ⟨D₂, S₂, -, -, -, r2⟩ := rates h.balR
  have e1 := h.balP.tendsto_shift_div.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
  have e2 := h.balR.tendsto_shift_div.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
  have e3 := (h.total_lim.const_mul C).eventually (gt_mem_nhds (show C * 0 < 1 by simp))
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp ((e1.and (e2.and e3)).and (h.near.and
    ((eventually_ge_atTop S₁).and ((eventually_ge_atTop S₂).and
      ((eventually_ge_atTop T₂).and (eventually_ge_atTop 1))))))
  refine ⟨S₃, fun T hT ↦ ?_⟩
  obtain ⟨⟨i1, i2, i3⟩, i4, i5, i6, i7, i8⟩ := hS₃ T hT
  obtain ⟨k1, k2, -⟩ := r1 T i5
  obtain ⟨k1', k2', -⟩ := r2 T i6
  have hS := mom_zero_pos h.balP.abs_right a T
  have hS' := mom_zero_pos h.balR.abs_right b T
  have hB := (h.size T i7).trans i3.le
  have hT0 : 0 < T := by linarith
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  set k' := halfGap (posHalf R) (negHalf R) b T with hk'
  set S := mom (posHalf P) a 0 T with hSd
  set S' := mom (posHalf R) b 0 T with hSd'
  have hk0 : 0 < k := by linarith
  have hk0' : 0 < k' := by linarith
  have l1 : Real.log (bigB (posHalf P) (negHalf P) a T) =
      Real.log 2 + Real.log S + Real.log k + a T ^ 2 / (2 * T) := by
    rw [bigB, ← hk, ← hSd, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) hk0.ne', Real.log_mul two_ne_zero hS.ne']
  have l2 : Real.log (bigB (posHalf R) (negHalf R) b T) =
      Real.log 2 + Real.log S' + Real.log k' + b T ^ 2 / (2 * T) := by
    rw [bigB, ← hk', ← hSd', Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) hk0'.ne', Real.log_mul two_ne_zero hS'.ne']
  have l3 : Real.log k ≤ Real.log 4 + Real.log k' := by
    rw [← Real.log_mul (by norm_num) hk0'.ne']
    exact Real.log_le_log hk0 (by linarith)
  have l4 : a T ^ 2 / (2 * T) - b T ^ 2 / (2 * T) ≤ 1 := by
    have e : a T ^ 2 / (2 * T) - b T ^ 2 / (2 * T) = (a T - b T) * ((a T / T + b T / T) / 2) := by
      field_simp; ring
    have j1 : |(a T / T + b T / T) / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith [abs_add_le (a T / T) (b T / T)]
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one₀ i4 (abs_nonneg _) j1
  have l5 := (abs_le.mp hB).1
  have l6 : Real.log S' ≤ Real.log (4 * Real.exp 2 * S) := by
    rw [Real.log_mul (by positivity) hS.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp]
    rw [l1, l2] at l5
    linarith
  exact (Real.log_le_log_iff hS' (by positivity)).mp l6

/-- **The difference is small.** -/
theorem Pair.small (h : Pair P R K a a' b b' C T₂ u) [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] {U : ℝ} (hU : 0 ≤ U) : ∃ C₁ T₁, 0 ≤ C₁ ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      ∀ z ζ : ℂ, ‖z - a T‖ ≤ U → ‖ζ - a T‖ ≤ U → tr volume (tails P R) T ζ = 0 →
        ‖tr volume (tails P R) T z‖ ≤ C₁ * mom (posHalf P) a 0 T / T := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  obtain ⟨C₁, S₁, hC₁, -, h1⟩ := heat_size h.endP h.balP U
  obtain ⟨C₂, S₂, hC₂, -, h2⟩ := heat_size h.endR h.balR (U + 1)
  obtain ⟨S₃, h3⟩ := h.mass
  obtain ⟨S₄, hS₄⟩ := eventually_atTop.mp ((h.balP.tendsto_shift_div.abs.eventually
    (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))).and h.near)
  set M := C₁ + C₂ * (4 * Real.exp 2) with hM
  set E := Real.exp (2 * U * (1 + U)) with hE
  refine ⟨E * M * (2 * U), max (max (max S₁ S₂) (max S₃ S₄)) 1, by positivity, le_max_right _ _,
    fun T hT z ζ hz hζ h0 ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨i1, i2⟩, i3, i4⟩, i5⟩ := hT
  obtain ⟨j1, j2⟩ := hS₄ T i4
  have hT0 : 0 < T := by linarith
  have hS := mom_zero_pos h.balP.abs_right a T
  have hq0 : 0 < √T := Real.sqrt_pos.mpr hT0
  have hq2 : √T * √T = T := Real.mul_self_sqrt hT0.le
  set S := mom (posHalf P) a 0 T with hSd
  have sub (x : ℂ) := peak_sub h.endP.pos.le h.endP.bound h.endR.bound hT0 x
  have both (x : ℂ) (hx : ‖x - a T‖ ≤ U) : ‖heat P T x - heat R T x‖ ≤ M * S := by
    have g1 := h1 T i1 (x - a T) hx
    have g2 := h2 T i2 (x - b T) (by
      have e : x - b T = (x - a T) + ((a T - b T : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith)
    rw [add_sub_cancel] at g1 g2
    have g3 := mul_le_mul_of_nonneg_left (h3 T i3) hC₂
    refine (norm_sub_le _ _).trans ?_
    rw [hM]
    linarith
  have ratio (x : ℂ) (hx : ‖x - a T‖ ≤ U) :
      ‖Complex.exp (x ^ 2 / (2 * T))‖ ≤ E * ‖Complex.exp (z ^ 2 / (2 * T))‖ := by
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    have e : x ^ 2 / (2 * (T : ℂ)) = (x - z) * (x + z) / (2 * T) + z ^ 2 / (2 * T) := by
      field_simp; ring
    rw [e, Complex.exp_add, norm_mul]
    refine mul_le_mul_of_nonneg_right ((Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
    have g1 : ‖x - z‖ ≤ 2 * U := by
      have : x - z = (x - a T) - (z - a T) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have g2 : ‖x + z‖ ≤ 2 * T * (1 + U) := by
      have : x + z = (x - a T) + (z - a T) + ((2 * a T : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      refine (norm_add₃_le).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
      have j3 : |a T| ≤ T := by
        rw [abs_div, abs_of_pos hT0, div_lt_one hT0] at j1
        exact j1.le
      nlinarith
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hT0.le, div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * U * (2 * T * (1 + U)) := by gcongr
      _ = _ := by ring
  set X := ‖Complex.exp (z ^ 2 / (2 * T))‖ with hX
  have hX0 : 0 < X := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hc : ‖Complex.I / ((√T : ℝ) : ℂ)‖ = 1 / √T := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have key := (convex_closedBall ((a T : ℝ) : ℂ) U).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ Symm.peak P T x - Symm.peak R T x)
    (f' := fun x ↦ Complex.I / (√T : ℝ) * (Complex.exp (x ^ 2 / (2 * T)) * heat P T x) -
      Complex.I / (√T : ℝ) * (Complex.exp (x ^ 2 / (2 * T)) * heat R T x))
    (C := 1 / √T * (E * X * (M * S)))
    (fun x _ ↦ ((peak_deriv (Symm.compact_of_bound h.endP.bound) hT0 x).sub
      (peak_deriv (Symm.compact_of_bound h.endR.bound) hT0 x)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm] at hx
      beta_reduce
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, hc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ratio x hx) (both x hx) (norm_nonneg _)
        (by positivity)) (by positivity))
    (mem_closedBall_iff_norm.mpr hζ) (mem_closedBall_iff_norm.mpr hz)
  beta_reduce at key
  rw [sub z, sub ζ, h0, mul_zero, sub_zero, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hq0.le, ← hX] at key
  have g1 : ‖z - ζ‖ ≤ 2 * U := by
    have : z - ζ = (z - a T) - (ζ - a T) := by ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have key2 : √T * X * ‖tr volume (tails P R) T z‖ ≤ 1 / √T * (E * X * (M * S)) * (2 * U) :=
    key.trans (mul_le_mul_of_nonneg_left g1 (by positivity))
  rw [le_div_iff₀ hT0]
  have key3 := mul_le_mul_of_nonneg_left key2 hq0.le
  have e1 : √T * (√T * X * ‖tr volume (tails P R) T z‖) =
      X * (‖tr volume (tails P R) T z‖ * T) := by
    linear_combination (X * ‖tr volume (tails P R) T z‖) * hq2
  have e2 : √T * (1 / √T * (E * X * (M * S)) * (2 * U)) = X * (E * M * (2 * U) * S) := by
    field_simp
  rw [e1, e2] at key3
  exact le_of_mul_le_mul_left key3 hX0

/-- The transform of a real density commutes with conjugation. -/
theorem tr_conj (μ : Measure ℝ) (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : tr μ f T (conj z) = conj (tr μ f T z) := by
  rw [tr, tr]
  refine Eq.trans ?_ (integral_conj (𝕜 := ℂ) (μ := μ))
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [map_mul, ← Complex.exp_conj, map_add, Complex.conj_ofReal]

end MMSE.Two
