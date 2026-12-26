import Two.Params
import Two.Slower
import Bounded.Late
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Two laws with equal weights at two common indices have close parameters. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- A quantity whose driving force is seen through a small quantity is small. -/
theorem seen {L L' Q Q' ρ v : ℝ → ℝ} {C T₁ : ℝ} (hC : 1 ≤ C)
    (hL : ∀ t, T₁ ≤ t → HasDerivAt L (L' t) t) (hQ : ∀ t, T₁ ≤ t → HasDerivAt Q (Q' t) t)
    (hL' : ∀ t, T₁ ≤ t → |L' t - ρ t * Q t / 2| ≤ C * v t) (hQ' : ∀ t, T₁ ≤ t → |Q' t| ≤ C * v t)
    (hρ : ∀ t, T₁ ≤ t → 1 / 2 ≤ ρ t ∧ ρ t ≤ 1) (hs : ∀ t, T₁ ≤ t → |L t| ≤ C * v t)
    (hv : ∀ t, T₁ ≤ t → 0 ≤ v t) (hn : ∀ t, T₁ ≤ t → ∀ s ∈ Icc t (t + 1), v s ≤ C * v t) :
    ∀ T, T₁ ≤ T → |Q T| ≤ 14 * (C * C) * v T := by
  -- the upper bound, for any such pair of functions
  have key : ∀ {L L' Q Q' : ℝ → ℝ}, (∀ t, T₁ ≤ t → HasDerivAt L (L' t) t) →
      (∀ t, T₁ ≤ t → HasDerivAt Q (Q' t) t) → (∀ t, T₁ ≤ t → |L' t - ρ t * Q t / 2| ≤ C * v t) →
      (∀ t, T₁ ≤ t → |Q' t| ≤ C * v t) → (∀ t, T₁ ≤ t → |L t| ≤ C * v t) →
      ∀ T, T₁ ≤ T → Q T ≤ 14 * (C * C) * v T := by
    intro L L' Q Q' hL hQ hL' hQ' hs T hT
    set m := C * C * v T with hm
    have hm0 : 0 ≤ m := by have := hv T hT; positivity
    have hb (s : ℝ) (h : s ∈ Icc T (T + 1)) : C * v s ≤ m := by
      have := mul_le_mul_of_nonneg_left (hn T hT s h) (by linarith : 0 ≤ C)
      rw [hm]; linarith
    by_cases h0 : Q T < 0
    · linarith
    rw [not_lt] at h0
    have hin (s : ℝ) (h : s ∈ Icc T (T + 1)) : T₁ ≤ s := hT.trans h.1
    have q1 (s : ℝ) (h : s ∈ Icc T (T + 1)) : Q T - m ≤ Q s := by
      have h1 := (convex_Icc T (T + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Q)
        (C := m) (fun x hx ↦ (hQ x (hin x hx)).hasDerivWithinAt)
        (fun x hx ↦ (hQ' x (hin x hx)).trans (hb x hx)) ⟨le_rfl, by linarith⟩ h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.1)] at h1
      have h2 : m * (s - T) ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [h.2]) hm0
      linarith [(abs_le.mp h1).1]
    have h1 := (convex_Icc T (T + 1)).mul_sub_le_image_sub_of_le_deriv (f := L)
      (C := Q T / 4 - 3 / 2 * m)
      (fun t ht ↦ (hL t (hin t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hL t (hin t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hL t (hin t ht')).deriv]
        have h2 := (abs_le.mp ((hL' t (hin t ht')).trans (hb t ht'))).1
        obtain ⟨r1, r2⟩ := hρ t (hin t ht')
        have h3 : ρ t * (Q T - m) ≤ ρ t * Q t :=
          mul_le_mul_of_nonneg_left (q1 t ht') (by linarith)
        have h4 : 1 / 2 * Q T ≤ ρ t * Q T := mul_le_mul_of_nonneg_right r1 h0
        have h5 : ρ t * m ≤ 1 * m := mul_le_mul_of_nonneg_right r2 hm0
        linarith) T ⟨le_rfl, by linarith⟩ (T + 1) ⟨by linarith, le_rfl⟩ (by linarith)
    have h2 := abs_le.mp ((hs T hT).trans (hb T ⟨le_rfl, by linarith⟩))
    have h3 := abs_le.mp ((hs (T + 1) (by linarith)).trans (hb (T + 1) ⟨by linarith, le_rfl⟩))
    linarith
  intro T hT
  have h1 := key hL hQ hL' hQ' hs T hT
  have h2 := key (L := fun t ↦ -L t) (L' := fun t ↦ -L' t) (Q := fun t ↦ -Q t) (Q' := fun t ↦ -Q' t)
    (fun t ht ↦ (hL t ht).neg) (fun t ht ↦ (hQ t ht).neg)
    (fun t ht ↦ by
      rw [show -L' t - ρ t * -Q t / 2 = -(L' t - ρ t * Q t / 2) by ring, abs_neg]; exact hL' t ht)
    (fun t ht ↦ by rw [abs_neg]; exact hQ' t ht) (fun t ht ↦ by rw [abs_neg]; exact hs t ht) T hT
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The exponent of a weight. -/
def expo (ρ : Measure ℝ) (a : ℝ → ℝ) (j : ℤ) (T : ℝ) : ℂ :=
  (log (bigB (posHalf ρ) (negHalf ρ) a T) : ℝ) +
    ((height j * Balance.slope (posHalf ρ) (negHalf ρ) a T / halfGap (posHalf ρ) (negHalf ρ) a T : ℝ) *
      Complex.I - (height j ^ 2 / (2 * T * halfGap (posHalf ρ) (negHalf ρ) a T ^ 2) : ℝ))

variable {P R : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure R] {K : ℝ} {a a' b b' : ℝ → ℝ}
  {z y : ℝ → ℂ} {j l : ℤ} {C T₁ : ℝ}

omit [IsFiniteMeasure P] in
theorem expo_im (j : ℤ) (T : ℝ) : (expo P a j T).im =
    height j * (Balance.slope (posHalf P) (negHalf P) a T / halfGap (posHalf P) (negHalf P) a T) := by
  simp only [expo, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  ring

omit [IsFiniteMeasure P] in
theorem expo_re (j : ℤ) (T : ℝ) : (expo P a j T).re = log (bigB (posHalf P) (negHalf P) a T) -
    height j ^ 2 * (1 / (2 * T * halfGap (posHalf P) (negHalf P) a T ^ 2)) := by
  simp only [expo, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The weight of a zero as an exponential up to a small factor. -/
theorem weight_expo (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C T₁) : ∃ C' T₂, 0 ≤ C' ∧ ∀ T, T₂ ≤ T → ∃ η : ℂ,
      ‖η‖ ≤ C' * spread (posHalf P) (negHalf P) a T ∧ ‖η‖ ≤ 1 / 8 ∧
        weight P T (z T) = Complex.exp (expo P a j T) * (1 + η) * ((-1) ^ j * Complex.I) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have h1 : Tendsto (fun T ↦ ‖phase (posHalf P) (negHalf P) a j T‖) atTop (𝓝 1) := by
    have h2 := ((h.tendsto_norm_phase j).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).add_const 1
    rw [mul_zero, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
    ring
  have h3 : Tendsto (fun T ↦ 2 * |C| * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.tendsto_spread.const_mul (2 * |C|)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((h1.eventually (lt_mem_nhds (by norm_num :
    (1 / 2 : ℝ) < 1))).and ((h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      ((h.tendsto_halfGap.eventually (lt_mem_nhds h.pos)).and (eventually_ge_atTop T₁))))
  refine ⟨2 * |C|, T₂, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hT₂ T hT
  obtain ⟨e, he, hw⟩ := hz.weight T g4
  set ph := phase (posHalf P) (negHalf P) a j T with hph
  have hv := h.spread_nonneg T
  have hph0 : ph ≠ 0 := norm_pos_iff.mp (by linarith)
  have hη : ‖e / ph‖ ≤ 2 * |C| * spread (posHalf P) (negHalf P) a T := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    have b1 : C * spread (posHalf P) (negHalf P) a T ≤ |C| * spread (posHalf P) (negHalf P) a T :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hv
    have b2 : 0 ≤ |C| * spread (posHalf P) (negHalf P) a T := by positivity
    nlinarith
  refine ⟨e / ph, hη, hη.trans g2.le, ?_⟩
  have hB := h.bigB_pos g3
  have e1 : ((bigB (posHalf P) (negHalf P) a T : ℝ) : ℂ) =
      Complex.exp ((log (bigB (posHalf P) (negHalf P) a T) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, exp_log hB]
  have e2 : ph + e = ph * (1 + e / ph) := by field_simp
  rw [hw, e2, e1, hph, phase, expo, Complex.exp_add]
  ring

/-- **Equal weights give close exponents.** -/
theorem expo_close (hP : Ends P K) (hR : Ends R K) (h : Balance (posHalf P) (negHalf P) K 0 a a')
    (h' : Balance (posHalf R) (negHalf R) K 0 b b') (hz : Follows P a z j C T₁)
    (hy : Follows R b y j C T₁) (hw : ∀ T, T₁ ≤ T → weight P T (z T) = weight R T (y T)) :
    ∃ C' T₂, 0 ≤ C' ∧ ∀ T, T₂ ≤ T → ‖expo P a j T - expo R b j T‖ ≤
      C' * (spread (posHalf P) (negHalf P) a T + spread (posHalf R) (negHalf R) b T) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have := hR.halves.neZero_right
  have := hR.halves.neZero_left
  obtain ⟨C₁, S₁, hC₁, h1⟩ := weight_expo hP h hz
  obtain ⟨C₂, S₂, hC₂, h2⟩ := weight_expo hR h' hy
  have him {Q : Measure ℝ} {α : ℝ → ℝ} {α' : ℝ → ℝ} [IsFiniteMeasure Q]
      (hQ : Balance (posHalf Q) (negHalf Q) K 0 α α') (hE : Ends Q K) :
      Tendsto (fun T ↦ (expo Q α j T).im) atTop (𝓝 0) := by
    have := hE.halves.neZero_right
    have := hE.halves.neZero_left
    have h3 := (hQ.tendsto_slope.div hQ.tendsto_halfGap hQ.pos.ne').const_mul (height j)
    rw [zero_div, mul_zero] at h3
    exact h3.congr fun T ↦ (expo_im j T).symm
  have h3 := (him h hP).sub (him h' hR)
  rw [sub_zero] at h3
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp ((h3.abs.eventually (gt_mem_nhds
    (show |(0 : ℝ)| < π by simpa using pi_pos))).and (eventually_ge_atTop T₁))
  refine ⟨3 * (C₁ + C₂), max (max S₁ S₂) S₃, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨η, n1, n2, e1⟩ := h1 T ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  obtain ⟨θ, m1, m2, e2⟩ := h2 T ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  obtain ⟨g1, g2⟩ := hS₃ T ((le_max_right _ _).trans hT)
  have hu : ((-1 : ℂ) ^ j * Complex.I) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) Complex.I_ne_zero
  have e3 : Complex.exp (expo P a j T) * (1 + η) = Complex.exp (expo R b j T) * (1 + θ) :=
    mul_right_cancel₀ hu (by rw [← e1, ← e2]; exact hw T g2)
  have hη : 7 / 8 ≤ ‖1 + η‖ := by
    have := norm_sub_le_norm_add (1 : ℂ) η
    rw [norm_one] at this
    linarith
  have hη0 : 1 + η ≠ 0 := norm_pos_iff.mp (by linarith)
  set ζ := (θ - η) / (1 + η) with hζ
  have hζn : ‖ζ‖ ≤ 2 * (‖θ‖ + ‖η‖) := by
    rw [hζ, norm_div, div_le_iff₀ (by linarith)]
    have b1 := norm_sub_le θ η
    have b2 := norm_nonneg θ
    have b3 := norm_nonneg η
    nlinarith
  have e4 : Complex.exp (expo P a j T - expo R b j T) = 1 + ζ := by
    rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), hζ]
    field_simp
    linear_combination e3
  have g3 := abs_lt.mp g1
  have e5 : expo P a j T - expo R b j T = Complex.log (1 + ζ) := by
    rw [← e4, Complex.log_exp (by rw [Complex.sub_im]; exact g3.1)
      (by rw [Complex.sub_im]; exact g3.2.le)]
  rw [e5]
  refine (Complex.norm_log_one_add_half_le_self (by linarith)).trans ?_
  have v1 := h.spread_nonneg T
  have v2 := h'.spread_nonneg T
  have b1 : 0 ≤ C₁ * spread (posHalf R) (negHalf R) b T := by positivity
  have b2 : 0 ≤ C₂ * spread (posHalf P) (negHalf P) a T := by positivity
  linarith

end MMSE.Two
