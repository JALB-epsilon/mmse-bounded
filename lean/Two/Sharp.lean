import Two.Second
import Two.Comp

/-! The zeros of a law with an end that is not isolated: position, speed and acceleration of their
height, up to an error that is small compared with the variances. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {z z' z'' : ℝ → ℂ} {j : ℤ}
  {C₀ T₀ S : ℝ}

/-- The variances vary slowly. -/
theorem slow_spread (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (h : ¬ Alone P K) : Slow (spread (posHalf P) (negHalf P) a) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  refine ⟨?_, hB.tendsto_spread, fun ε hε ↦ ?_⟩
  · obtain ⟨c, T₁, hc, -, h1⟩ := spread_wide hP hB h one_pos
    filter_upwards [eventually_ge_atTop T₁] with T hT
    exact (mul_pos hc (Real.exp_pos _)).trans_le (h1 T hT)
  · obtain ⟨T₁, -, h1⟩ := spread_slow hP hB h hε
    filter_upwards [eventually_ge_atTop T₁] with T hT
    obtain ⟨v', h2, h3⟩ := h1 T hT
    rw [h2.deriv]
    exact ⟨h2, h3⟩

/-- First and second derivative at the center from a bound on the unit disc. -/
theorem two_derivs {φ : ℂ → ℂ} {B : ℝ} (h : DifferentiableOn ℂ φ (ball 0 1))
    (hB : ∀ t ∈ ball (0 : ℂ) 1, ‖φ t‖ ≤ B) : ‖deriv φ 0‖ ≤ 2 * B ∧ ‖deriv (deriv φ) 0‖ ≤ 8 * B := by
  have hs : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := (h.mono hs).diffContOnCl_ball le_rfl
  have hb : ∀ t ∈ sphere (0 : ℂ) (1 / 2), ‖φ t‖ ≤ B := fun t ht ↦ hB t (hs (sphere_subset_closedBall ht))
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 (by norm_num) hc hb
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num) hc hb
  rw [iteratedDeriv_one] at h1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  norm_num [Nat.factorial] at h1 h2
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **The height of a zero**, with its speed and its acceleration. -/
theorem sharp_zero (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) (hal : ¬ Alone P K)
    (hd : ∀ T, S < T → HasDerivAt z (z' T) T ∧ HasDerivAt z' (z'' T) T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop,
      |(z T).im - height j / halfGap (posHalf P) (negHalf P) a T| ≤
        η * spread (posHalf P) (negHalf P) a T ∧
      |(z' T).im + height j / (2 * halfGap (posHalf P) (negHalf P) a T) *
        spread (posHalf P) (negHalf P) a T| ≤ η * spread (posHalf P) (negHalf P) a T ∧
      |(z'' T).im| ≤ η * spread (posHalf P) (negHalf P) a T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  obtain ⟨T₁, hT₁, h1⟩ := second hP hB hz hal (show 0 < η / 8 by positivity)
  choose! ω hω hb he using h1
  obtain ⟨S₄, hS₄, hl⟩ := hB.late (η := K / 8) (by positivity)
  set p := posHalf P with hp
  set n := negHalf P with hn
  let W : ℝ → ℂ → ℂ := fun T t ↦ line P a j T t + ω T t
  have dl (T : ℝ) (t : ℂ) : HasDerivAt (line P a j T) (-(middle p n a T : ℂ)) t := by
    unfold line
    refine ((((hasDerivAt_id t).const_mul (middle p n a T : ℂ)).const_sub (a T : ℂ)).add_const
      _).congr_deriv ?_
    ring
  have hW (T : ℝ) (hT : T₁ < T) : DifferentiableOn ℂ (W T) (ball 0 1) := fun t ht ↦
    (dl T t).differentiableAt.differentiableWithinAt.add (hω T hT.le t ht)
  have hWe (T : ℝ) (hT : T₁ < T) (t : ℝ) (ht : |t| < 1) : W T t = z (T + t) := he T hT.le t ht
  have hW' (T : ℝ) (hT : max T₁ S + 1 < T) : DifferentiableOn ℂ (deriv (W T)) (ball 0 1) :=
    (hW T (by linarith [le_max_left T₁ S])).deriv isOpen_ball
  have hWe' (T : ℝ) (hT : max T₁ S + 1 < T) (t : ℝ) (ht : |t| < 1) : deriv (W T) t = z' (T + t) := by
    have ht' := abs_lt.mp ht
    exact (germ_at hW hWe T (by linarith [le_max_left T₁ S]) t ht).unique
      (hd (T + t) (by linarith [le_max_right T₁ S])).1
  filter_upwards [eventually_gt_atTop (max T₁ S + 1), eventually_ge_atTop S₄] with T hT hT4
  have hT1 : T₁ < T := by linarith [le_max_left T₁ S]
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hv0 : 0 ≤ spread p n a T := hB.spread_nonneg T
  obtain ⟨-, l2, l3⟩ := hl T hT4
  have l2 := abs_le.mp l2
  have l3 := abs_le.mp l3
  have k1 : K / 2 ≤ halfGap p n a T := by rw [halfGap]; linarith
  set k := halfGap p n a T with hk
  have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  set x := var p a T with hx
  set y := var n a T with hy
  have ev : spread p n a T = x + y := rfl
  set v := spread p n a T with hv
  -- the first correction and its derivatives
  let r : ℝ := height j / k
  have eb (t : ℂ) : bend P a j T t = -(1 / (4 * (k : ℂ))) * (((x : ℂ) - y) * ((k : ℂ) ^ 2 * t ^ 2 -
      ((height j : ℝ) / (k : ℂ)) ^ 2 + t) +
        2 * Complex.I * ((height j : ℝ) / (k : ℂ)) * k * t * ((x : ℂ) + y)) := rfl
  let β₁ : ℂ → ℂ := fun t ↦ -(1 / (4 * (k : ℂ))) * (((x : ℂ) - y) * ((k : ℂ) ^ 2 * (2 * t) + 1) +
    2 * Complex.I * ((height j : ℝ) / (k : ℂ)) * k * ((x : ℂ) + y))
  let β₂ : ℂ := -(1 / (4 * (k : ℂ))) * (((x : ℂ) - y) * ((k : ℂ) ^ 2 * 2))
  have db (t : ℂ) : HasDerivAt (bend P a j T) (β₁ t) t := by
    have h2 : HasDerivAt (fun t : ℂ ↦ t) 1 t := hasDerivAt_id t
    have h3 := ((((((h2.pow 2).const_mul ((k : ℂ) ^ 2)).sub_const
      (((height j : ℝ) / (k : ℂ)) ^ 2)).add h2).const_mul ((x : ℂ) - y)).add
        ((h2.const_mul (2 * Complex.I * ((height j : ℝ) / (k : ℂ)) * k)).mul_const
          ((x : ℂ) + y))).const_mul (-(1 / (4 * (k : ℂ))))
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [eb]; rfl
    · simp only [β₁]; push_cast; ring
  have db' (t : ℂ) : HasDerivAt β₁ β₂ t := by
    have h2 : HasDerivAt (fun t : ℂ ↦ t) 1 t := hasDerivAt_id t
    have h3 := (((((h2.const_mul (2 : ℂ)).const_mul ((k : ℂ) ^ 2)).add_const 1).const_mul
      ((x : ℂ) - y)).add_const (2 * Complex.I * ((height j : ℝ) / (k : ℂ)) * k *
        ((x : ℂ) + y))).const_mul (-(1 / (4 * (k : ℂ))))
    refine h3.congr_deriv ?_
    simp only [β₂]; ring
  have ederiv : deriv (bend P a j T) = β₁ := funext fun t ↦ (db t).deriv
  -- the difference
  let φ : ℂ → ℂ := fun t ↦ ω T t - bend P a j T t
  have dφ : DifferentiableOn ℂ φ (ball 0 1) := fun t ht ↦
    (hω T hT1.le t ht).sub (db t).differentiableAt.differentiableWithinAt
  obtain ⟨n1, n2⟩ := two_derivs dφ (hb T hT1.le)
  have atω {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : HasDerivAt (ω T) (deriv (ω T) t) t :=
    ((hω T hT1.le).differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have eφ (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : deriv φ t = deriv (ω T) t - β₁ t :=
    ((atω ht).sub (db t)).deriv
  have eW (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : deriv (W T) t = -(middle p n a T : ℂ) + deriv (ω T) t :=
    ((dl T t).add (atω ht)).deriv
  have q0 : z T = line P a j T 0 + ω T 0 := by
    have := hWe T hT1 0 (by simp)
    simp only [Complex.ofReal_zero, add_zero] at this
    exact this.symm
  have q1 : z' T = -(middle p n a T : ℂ) + (deriv φ 0 + β₁ 0) := by
    have := hWe' T hT 0 (by simp)
    simp only [Complex.ofReal_zero, add_zero] at this
    rw [← this, eW 0 z0, eφ 0 z0]; ring
  have q2 : z'' T = deriv (deriv φ) 0 + β₂ := by
    have h2 := germ_at hW' hWe' T hT 0 (by simp)
    simp only [Complex.ofReal_zero, add_zero] at h2
    have h3 := h2.unique (hd T (by linarith [le_max_right T₁ S])).2
    rw [← h3]
    have e1 : deriv (W T) =ᶠ[𝓝 0] fun t ↦ -(middle p n a T : ℂ) + (deriv φ t + β₁ t) := by
      filter_upwards [isOpen_ball.mem_nhds z0] with t ht
      rw [eW t ht, eφ t ht]; ring
    rw [e1.deriv_eq]
    have h4 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      ((dφ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds z0)).hasDerivAt
    exact ((h4.add (db' 0)).const_add _).deriv
  have er : ((height j : ℝ) : ℂ) / (k : ℂ) = (r : ℂ) := by simp only [r]; push_cast; rfl
  have ek : (1 : ℂ) / (4 * (k : ℂ)) = ((1 / (4 * k) : ℝ) : ℂ) := by push_cast; rfl
  have w0 : ‖φ 0‖ ≤ η / 8 * v := hb T hT1.le 0 z0
  have im_le (u : ℂ) : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (z T).im - height j / k = (φ 0).im := by
      have e2 : z T = line P a j T 0 + (φ 0 + bend P a j T 0) := by rw [q0]; simp only [φ]; ring
      have e3 : (bend P a j T 0).im = 0 := by
        have : bend P a j T 0 = ((-(1 / (4 * k)) * ((x - y) * (-(r ^ 2))) : ℝ) : ℂ) := by
          rw [eb, er, ek]; push_cast; ring
        rw [this, Complex.ofReal_im]
      have e4 : (line P a j T 0).im = height j / k := by
        rw [line, mul_zero, sub_zero, Complex.add_im, Complex.ofReal_im, zero_add,
          Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [e2, Complex.add_im, Complex.add_im, e3, e4]; ring
    rw [e1]
    refine (im_le _).trans (w0.trans ?_)
    have : 0 ≤ η * v := by positivity
    linarith
  · have e1 : (z' T).im + height j / (2 * k) * v = (deriv φ 0).im := by
      have e2 : β₁ 0 = ((-(1 / (4 * k)) * (x - y) : ℝ) : ℂ) +
          ((-(1 / (4 * k)) * (2 * r * k * (x + y)) : ℝ) : ℂ) * Complex.I := by
        simp only [β₁]; rw [er, ek]; push_cast; ring
      rw [q1, e2, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.add_im,
        Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, ev]
      simp only [r]
      field_simp
      ring
    rw [e1]
    refine (im_le _).trans (n1.trans ?_)
    have : 0 ≤ η * v := by positivity
    linarith
  · have e1 : (z'' T).im = (deriv (deriv φ) 0).im := by
      have e2 : β₂ = ((-(1 / (4 * k)) * ((x - y) * (k ^ 2 * 2)) : ℝ) : ℂ) := by
        simp only [β₂]; rw [ek]; push_cast; ring
      rw [q2, e2, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [e1]
    refine (im_le _).trans (n2.trans (le_of_eq ?_))
    ring

end MMSE.Two
