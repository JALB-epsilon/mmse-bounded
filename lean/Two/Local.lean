import Two.Extend

/-! The zero with a given index, extended holomorphically to complex times near a late time. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {z : ℝ → ℂ} {j : ℤ} {C₀ T₀ : ℝ}

/-- The straight line followed by the zero. -/
def line (P : Measure ℝ) (a : ℝ → ℝ) (j : ℤ) (T : ℝ) (t : ℂ) : ℂ :=
  a T - middle (posHalf P) (negHalf P) a T * t +
    (height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I

set_option maxHeartbeats 1000000 in
/-- **The zero near a late time.** In the coordinate `u` from the moving balance point the zero is
`i q / k + ω t`, with `ω` holomorphic of the size of the variances. -/
theorem local_zero (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) : ∃ C T₁, 0 ≤ C ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → ∃ ω : ℂ → ℂ,
      DifferentiableOn ℂ ω (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1,
        ‖ω t‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
        frame (posHalf P) (negHalf P) a T t
          ((height j / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I + ω t) = 0 ∧
        cheat P (T + t) (line P a j T t + ω t) = 0) ∧
      ∀ t : ℝ, |t| < 1 → line P a j T t + ω t = z (T + t) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := h.pos
  set p := posHalf P with hp
  set n := negHalf P with hn
  set q := |height j| with hq
  set U := 2 * q / K + 3 with hU
  obtain ⟨C₁, S₁, hC₁, -, f1⟩ := h.frame_near U 1
  obtain ⟨C₂, S₂, hC₂, -, f2⟩ := h.deriv_frame_near U 1
  obtain ⟨C₃, S₃, hC₃, hS₃, f3⟩ := drift_near h
  set ρ := min (1 / (16 * K)) 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρK : 2 * K * ρ ≤ 1 / 8 := by
    have h1 : ρ ≤ 1 / (16 * K) := min_le_left _ _
    calc 2 * K * ρ ≤ 2 * K * (1 / (16 * K)) := by gcongr
      _ = 1 / 8 := by field_simp; norm_num
  -- the total constant, and late times
  set E := 2 * C₁ / K + 2 * C₂ / K + (|C₀| * C₃ + C₃ + 4 * q * C₃ / K ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hsm : Tendsto (fun T ↦ E * spread p n a T) atTop (𝓝 0) := by
    simpa using h.tendsto_spread.const_mul E
  obtain ⟨S₄, hS₄⟩ := eventually_atTop.mp (hsm.eventually (gt_mem_nhds
    (show (0 : ℝ) < min ρ (1 / 2) by positivity)))
  refine ⟨2 * C₁ / K, max (max (max (S₁ + 1) S₂) (max S₃ S₄)) (max (T₀ + 1) 1), by positivity,
    (le_max_right _ _).trans (le_max_right _ _), fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨i1, i2⟩, i3, i4⟩, i5, i6⟩ := hT
  obtain ⟨k1, k2, g1⟩ := f1 T (by linarith)
  obtain ⟨-, -, g2⟩ := f2 T i2
  have g3 := f3 T i3
  have g4 := hS₄ T i4
  have hTpos : 0 < T := by linarith
  set v := spread p n a T with hv
  have hv0 : 0 ≤ v := h.spread_nonneg T
  set k := halfGap p n a T with hk
  set d := middle p n a T with hd
  have hk0 : 0 < k := by linarith
  have ev : E * v < ρ ∧ E * v < 1 / 2 := ⟨g4.trans_le (min_le_left _ _), g4.trans_le (min_le_right _ _)⟩
  have e1v : 2 * C₁ / K * v ≤ E * v := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 2 * C₂ / K + (|C₀| * C₃ + C₃ + 4 * q * C₃ / K ^ 2) := by positivity
    linarith) hv0
  have e2v : 2 * C₂ / K * v ≤ E * v := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 2 * C₁ / K + (|C₀| * C₃ + C₃ + 4 * q * C₃ / K ^ 2) := by positivity
    linarith) hv0
  have e3v : (|C₀| * C₃ + C₃ + 4 * q * C₃ / K ^ 2) * v ≤ E * v := mul_le_mul_of_nonneg_right (by
    have : 0 ≤ 2 * C₁ / K + 2 * C₂ / K := by positivity
    linarith) hv0
  set u₀ : ℂ := (height j / k : ℝ) * Complex.I with hu₀
  have hku (w : ℂ) : (k : ℂ) * (u₀ + w) = (height j : ℝ) * Complex.I + k * w := by
    rw [hu₀]
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    field_simp
  have hu₀n : ‖u₀‖ ≤ 2 * q / K := by
    rw [hu₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hk0, div_le_div_iff₀ hk0 hK]
    have : 0 ≤ |height j| := abs_nonneg _
    nlinarith
  have hUin (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖u₀ + w‖ ≤ U := by
    linarith [norm_add_le u₀ w]
  have hknorm : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]
  set κ : ℂ := (sgn j * k)⁻¹ with hκ
  have hκ0 : κ ≠ 0 := inv_ne_zero (mul_ne_zero (sgn_ne j) (by exact_mod_cast hk0.ne'))
  have hκn : ‖κ‖ ≤ 2 / K := by
    rw [hκ, norm_inv, norm_mul, norm_sgn, one_mul, hknorm, inv_eq_one_div, div_le_div_iff₀ hk0 hK]
    linarith
  have hjoint := (h.heat_frame T).joint
  have hds (t : ℂ) : Differentiable ℂ (frame p n a T t) :=
    differentiableOn_univ.mp (hjoint.space t (mem_univ _))
  let Φ : ℂ → ℂ → ℂ := fun t w ↦ frame p n a T t (u₀ + w) * κ
  -- the derivative of the reduced function is close to two
  have hder (t : ℂ) (w : ℂ) : HasDerivAt (fun w ↦ Φ t w - 2 * w)
      (deriv (frame p n a T t) (u₀ + w) * κ - 2) w := by
    have h1 := ((hds t (u₀ + w)).hasDerivAt.comp_const_add u₀ w).mul_const κ
    refine (h1.sub ((hasDerivAt_id w).const_mul 2)).congr_deriv (by ring)
  have hdn (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) ρ) :
      ‖deriv (frame p n a T t) (u₀ + w) * κ - 2‖ ≤ 1 := by
    have hw' := mem_closedBall_zero_iff.mp hw
    have h1 := g2 t (u₀ + w) (mem_ball_zero_iff.mp ht).le (hUin w (hw'.trans hρ1))
    rw [hku, sinh_shift] at h1
    have h2 : (2 * (k : ℂ) * (sgn j * Complex.cosh (k * w))) * κ = 2 * Complex.cosh (k * w) := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      have := sgn_ne j
      rw [hκ]; field_simp
    have h3 : deriv (frame p n a T t) (u₀ + w) * κ - 2 =
        (deriv (frame p n a T t) (u₀ + w) - 2 * (k : ℂ) * (sgn j * Complex.cosh (k * w))) * κ +
          2 * (Complex.cosh (k * w) - 1) := by
      linear_combination h2
    have h4 : ‖(k : ℂ) * w‖ ≤ 1 / 8 := by
      rw [norm_mul, hknorm]
      exact (mul_le_mul k2 hw' (norm_nonneg _) (by positivity)).trans hρK
    have h5 := norm_cosh_sub_one_le (h4.trans (by norm_num))
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have h6 := mul_le_mul h1 hκn (norm_nonneg _) (by positivity)
    have h7 : C₂ * v * (2 / K) = 2 * C₂ / K * v := by ring
    linarith [ev.2]
  have hL (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ∀ w ∈ closedBall (0 : ℂ) ρ,
      ∀ w' ∈ closedBall (0 : ℂ) ρ, ‖(Φ t w - 2 * w) - (Φ t w' - 2 * w')‖ ≤ ‖w - w'‖ := by
    intro w hw w' hw'
    have h1 := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hder t x).hasDerivWithinAt) (hdn t ht) hw' hw
    rwa [one_mul] at h1
  have hzero (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ‖Φ t 0‖ ≤ 2 * C₁ / K * v := by
    have h1 := g1 t (u₀ + 0) (mem_ball_zero_iff.mp ht).le (hUin 0 (by simp))
    rw [hku, cosh_shift, mul_zero, Complex.sinh_zero, mul_zero, mul_zero, sub_zero] at h1
    change ‖frame p n a T t (u₀ + 0) * κ‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul h1 hκn (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  obtain ⟨ω, hω, hω'⟩ := exists_solution (Φ := Φ) (c := 0) (r := 1) (ρ := ρ) hρ0.le
    (fun W hW _ ↦ (((joint_differentiableOn hjoint isOpen_univ isOpen_univ).comp
      (f := fun t ↦ (t, u₀ + W t)) (differentiableOn_id.prodMk (hW.const_add u₀))
        fun t _ ↦ ⟨mem_univ _, mem_univ _⟩)).mul_const κ) hL
    fun t ht ↦ (hzero t ht).trans (e1v.trans ev.1.le)
  have hframe (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : frame p n a T t (u₀ + ω t) = 0 :=
    (mul_eq_zero.mp (hω' t ht).2).resolve_right hκ0
  have hline (t : ℂ) : line P a j T t = a T - d * t + u₀ := rfl
  have hcheat (t u : ℂ) : cheat P (T + t) (a T - d * t + u) = mom p a 0 T *
      Complex.exp (d * u + t * ((k ^ 2 - d ^ 2) / 2 : ℝ)) * frame p n a T t u := by
    rw [← cheat_halves hP]; exact h.cheat_frame hTpos t u
  refine ⟨ω, hω, fun t ht ↦ ⟨(hω' t ht).1.trans (hzero t ht), hframe t ht, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hline, add_assoc, hcheat, hframe t ht, mul_zero]
  · -- at real times this is the given zero
    have ht1 : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact ht
    have ht' := abs_lt.mp ht
    obtain ⟨m1, m2, m3⟩ := g3 t ⟨ht'.1.le, ht'.2.le⟩
    have hT' : T₀ ≤ T + t := by linarith
    set w := z (T + t) - (a T - d * t) - u₀ with hw
    have hzw : z (T + t) = a T - d * t + (u₀ + w) := by rw [hw]; ring
    have hk' : K / 2 ≤ halfGap p n a (T + t) := (f1 (T + t) (by linarith)).1
    have hwn : ‖w‖ ≤ (|C₀| * C₃ + C₃ + 4 * q * C₃ / K ^ 2) * v := by
      have h1 := hz.near (T + t) hT'
      have e1 : w = (z (T + t) - (a (T + t) + (height j / halfGap p n a (T + t) : ℝ) * Complex.I)) +
          ((a (T + t) - (a T - d * t) : ℝ) : ℂ) +
          ((height j / halfGap p n a (T + t) - height j / k : ℝ) : ℂ) * Complex.I := by
        rw [hw, hu₀]; push_cast; ring
      have h2 : |height j / halfGap p n a (T + t) - height j / k| ≤ 4 * q * C₃ / K ^ 2 * v := by
        have hk1 : 0 < halfGap p n a (T + t) := by linarith
        have e2 : height j / halfGap p n a (T + t) - height j / k =
            height j * (k - halfGap p n a (T + t)) / (halfGap p n a (T + t) * k) := by field_simp
        have h3 : K ^ 2 / 4 ≤ halfGap p n a (T + t) * k := by nlinarith
        rw [e2, abs_div, abs_mul, abs_of_pos (mul_pos hk1 hk0), abs_sub_comm]
        calc _ ≤ q * (C₃ * v) / (K ^ 2 / 4) := by gcongr
          _ = _ := by field_simp
      have h4 : C₀ * spread p n a (T + t) ≤ |C₀| * (C₃ * v) :=
        mul_le_mul (le_abs_self _) m1 (h.spread_nonneg _) (abs_nonneg _)
      rw [e1]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith
    have hwm : w ∈ closedBall (0 : ℂ) ρ :=
      mem_closedBall_zero_iff.mpr (hwn.trans (e3v.trans ev.1.le))
    have hωm : ω t ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.mpr
      ((hω' t ht1).1.trans ((hzero t ht1).trans (e1v.trans ev.1.le)))
    have hΦw : Φ t w = 0 := by
      have h1 : cheat P (T + t) (a T - d * t + (u₀ + w)) = 0 := by
        rw [← hzw]
        have := hz.zero (T + t) hT'
        rw [← cheat_ofReal] at this
        push_cast at this
        exact this
      rw [hcheat] at h1
      have h2 : (mom p a 0 T : ℂ) ≠ 0 := by exact_mod_cast (mom_zero_pos h.abs_right a T).ne'
      have h3 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h2 (Complex.exp_ne_zero _))
      change frame p n a T t (u₀ + w) * κ = 0
      rw [h3, zero_mul]
    have h5 := residual (Φ := Φ) (hL t ht1) hωm hwm
    rw [hΦw, (hω' t ht1).2, sub_zero, norm_zero] at h5
    have h6 : ω t = w := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h5 (norm_nonneg _)))
    rw [hline, h6, hzw]; ring

end MMSE.Two
