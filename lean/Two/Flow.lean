import Two.Modes
import Two.Choice
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A linear flow on `[-1, 1]` with a backward heat operator: evolution of its components along
the sine functions, and of its energy. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

/-- Derivative under the integral over `[-1, 1]`. -/
theorem hasDerivAt_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → ℝ → E} {T₀ T : ℝ} (hT : T₀ < T)
    (hf : ∀ t, T₀ < t → ∀ x, HasDerivAt (fun t ↦ f t x) (f' t x) t)
    (hc : ContinuousOn (Function.uncurry f') (Ioi T₀ ×ˢ univ))
    (hcf : ∀ t, T₀ < t → Continuous (f t)) :
    HasDerivAt (fun t ↦ ∫ x in (-1 : ℝ)..1, f t x) (∫ x in (-1 : ℝ)..1, f' T x) T := by
  set δ := (T - T₀) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsub : ∀ t ∈ Metric.closedBall T δ, T₀ < t := fun t ht ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have := (abs_le.mp ht).1
    rw [hδ] at this
    linarith
  obtain ⟨C, hC⟩ := ((isCompact_closedBall T δ).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hc.mono fun q hq ↦ ⟨hsub _ hq.1, mem_univ _⟩)
  have hslice : Continuous (f' T) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have h1 : ContinuousAt (Function.uncurry f') (T, x) :=
      hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hT, mem_univ x⟩)
    exact ContinuousAt.comp (x := x) (f := fun x : ℝ ↦ (T, x)) (g := Function.uncurry f') h1
      (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds T hδ0) ?_ ((hcf T hT).intervalIntegrable _ _)
    hslice.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [lt_mem_nhds hT] with t ht using (hcf t ht).aestronglyMeasurable
  · refine Eventually.of_forall fun x hx t ht ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    exact hC (t, x) ⟨Metric.ball_subset_closedBall ht, Ioc_subset_Icc_self hx⟩
  · exact Eventually.of_forall fun x _ t ht ↦ hf t (hsub t (Metric.ball_subset_closedBall ht)) x

/-- A solution on `[-1, 1]` of a backward heat equation with small lower order terms. -/
structure Flow (V V' Vx Vxx p : ℝ → ℝ → ℂ) (κ p₀ q₁ q₂ ε : ℝ → ℝ) (T₀ : ℝ) : Prop where
  time : ∀ T, T₀ < T → ∀ x, HasDerivAt (fun t ↦ V t x) (V' T x) T
  space : ∀ T, T₀ < T → ∀ x, HasDerivAt (V T) (Vx T x) x
  space' : ∀ T, T₀ < T → ∀ x, HasDerivAt (Vx T) (Vxx T x) x
  cont_val : ContinuousOn (Function.uncurry V) (Ioi T₀ ×ˢ univ)
  cont : ContinuousOn (Function.uncurry V') (Ioi T₀ ×ˢ univ)
  cont_space : ∀ T, T₀ < T → Continuous (Vxx T)
  cont_p : ∀ T, T₀ < T → Continuous (p T)
  eq : ∀ T, T₀ < T → ∀ x, V' T x = -(κ T) * Vxx T x + (p₀ T + p T x) * V T x +
    (q₁ T * x - q₂ T * Complex.I) * Vx T x
  small : ∀ T, T₀ < T → ∀ x ∈ Icc (-1 : ℝ) 1, ‖p T x‖ ≤ ε T
  right : ∀ T, T₀ < T → V T 1 = 0
  left : ∀ T, T₀ < T → V T (-1) = 0

/-- The energy. -/
def size (V : ℝ → ℝ → ℂ) (T : ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, ‖V T x‖ ^ 2

/-- The bound for the remainder in the equation of a component. -/
def slack (q₁ q₂ ε : ℝ → ℝ) (k : ℕ) (T : ℝ) : ℝ := ε T + (freq k + 1) * (|q₁ T| + |q₂ T|)

theorem freq_nonneg (k : ℕ) : 0 ≤ freq k := by unfold freq; positivity

theorem hasDerivAt_angle (k : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ ↦ k * angle x) (freq k) x := by
  have h4 := ((((hasDerivAt_id x).add_const 1).const_mul π).div_const 2).const_mul (k : ℝ)
  refine h4.congr_deriv ?_
  rw [freq]; ring

theorem hasDerivAt_mode (k : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ ↦ (mode k x : ℂ))
    ((freq k * cos (k * angle x) : ℝ) : ℂ) x := by
  refine (((Real.hasDerivAt_sin (k * angle x)).comp x (hasDerivAt_angle k x)).ofReal_comp).congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_comode (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((freq k * cos (k * angle x) : ℝ) : ℂ))
      ((-(freq k ^ 2 * mode k x) : ℝ) : ℂ) x := by
  refine ((((Real.hasDerivAt_cos (k * angle x)).comp x (hasDerivAt_angle k x)).const_mul
    (freq k)).ofReal_comp).congr_deriv ?_
  rw [mode]; push_cast; ring

theorem mode_right (k : ℕ) : mode k 1 = 0 := by
  rw [mode, angle, show (k : ℝ) * (π * (1 + 1) / 2) = k * π by ring]
  exact sin_nat_mul_pi k

theorem mode_left (k : ℕ) : mode k (-1) = 0 := by simp [mode, angle]

theorem abs_mode_le (k : ℕ) (x : ℝ) : |mode k x| ≤ 1 := abs_sin_le_one _

/-- The integral of a derivative of a function that vanishes at both ends. -/
theorem int_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B B' : ℝ → E} (h : ∀ x, HasDerivAt B (B' x) x) (hc : Continuous B')
    (h1 : B 1 = 0) (h2 : B (-1) = 0) : ∫ x in (-1 : ℝ)..1, B' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x) (hc.intervalIntegrable _ _),
    h1, h2, sub_zero]

/-- The square of the mean size is at most twice the energy. -/
theorem sq_int_le {u : ℝ → ℂ} (hu : Continuous u) :
    (∫ x in (-1 : ℝ)..1, ‖u x‖) ^ 2 ≤ 2 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 := by
  set m := ∫ x in (-1 : ℝ)..1, ‖u x‖ with hm
  have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, (‖u x‖ ^ 2 - m * ‖u x‖ + m ^ 2 / 4) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by nlinarith [sq_nonneg (‖u x‖ - m / 2)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by simp), intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ← hm] at h1
  generalize hN : ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 = N
  have h2 : 0 ≤ N - m * m + (1 - -1) * (m ^ 2 / 4) := by rw [← hN]; exact h1
  clear_value m
  have h3 : N - m * m + (1 - -1) * (m ^ 2 / 4) = N - m ^ 2 / 2 := by ring
  rw [h3] at h2
  calc m ^ 2 = 2 * (m ^ 2 / 2) := by ring
    _ ≤ 2 * N := mul_le_mul_of_nonneg_left (sub_nonneg.mp h2) (by norm_num)

theorem norm_coef_le {u : ℝ → ℂ} (hu : Continuous u) (k : ℕ) :
    ‖coef u k‖ ≤ ∫ x in (-1 : ℝ)..1, ‖u x‖ := by
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun x _ ↦ ?_) (hu.norm.intervalIntegrable _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_mode_le k x)

namespace Flow

variable {V V' Vx Vxx p : ℝ → ℝ → ℂ} {κ p₀ q₁ q₂ ε : ℝ → ℝ} {T₀ T : ℝ}

theorem cont_V (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) : Continuous (V T) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.space T hT x).continuousAt

theorem cont_Vx (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) : Continuous (Vx T) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.space' T hT x).continuousAt

/-- Derivative of a component. -/
theorem hasDerivAt_coef (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (k : ℕ) :
    HasDerivAt (fun t ↦ coef (V t) k) (coef (V' T) k) T := by
  have hm : Continuous fun q : ℝ × ℝ ↦ (mode k q.2 : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_mode k).comp continuous_snd)
  refine hasDerivAt_int (f := fun t x ↦ (mode k x : ℂ) * V t x)
    (f' := fun t x ↦ (mode k x : ℂ) * V' t x) hT (fun t ht x ↦ (h.time t ht x).const_mul _)
    (hm.continuousOn.mul h.cont) fun t ht ↦ ?_
  have h1 := h.cont_V ht
  have h2 := continuous_mode k
  fun_prop

/-- **The equation of a component.** -/
theorem coef_near (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (k : ℕ) :
    ‖coef (V' T) k - ((κ T * freq k ^ 2 + p₀ T : ℝ) : ℂ) * coef (V T) k‖ ≤
      slack q₁ q₂ ε k T * ∫ x in (-1 : ℝ)..1, ‖V T x‖ := by
  have hV := h.cont_V hT
  have hVx := h.cont_Vx hT
  have hVxx := h.cont_space T hT
  have hp := h.cont_p T hT
  have hmc := continuous_mode k
  have hac : Continuous angle := by unfold angle; fun_prop
  let r : ℝ → ℂ := fun x ↦ mode k x * p T x -
    ((freq k * cos (k * angle x) : ℝ) * (q₁ T * x - q₂ T * Complex.I) + mode k x * q₁ T)
  have hr : Continuous r := by fun_prop
  let B : ℝ → ℂ := fun x ↦ -(κ T) * (mode k x * Vx T x - (freq k * cos (k * angle x) : ℝ) * V T x) +
    mode k x * (q₁ T * x - q₂ T * Complex.I) * V T x
  let B' : ℝ → ℂ := fun x ↦ -(κ T) * (mode k x * Vxx T x + (freq k ^ 2 * mode k x : ℝ) * V T x) +
    (((freq k * cos (k * angle x) : ℝ) * (q₁ T * x - q₂ T * Complex.I) + mode k x * q₁ T) * V T x +
      mode k x * (q₁ T * x - q₂ T * Complex.I) * Vx T x)
  have hB' : Continuous B' := by fun_prop
  have hB (x : ℝ) : HasDerivAt B (B' x) x := by
    have h1 := hasDerivAt_mode k x
    have h2 := hasDerivAt_comode k x
    have h3 : HasDerivAt (fun x : ℝ ↦ (q₁ T * x - q₂ T * Complex.I : ℂ)) (q₁ T) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (q₁ T : ℂ)).sub_const (q₂ T * Complex.I)
    refine ((((h1.mul (h.space' T hT x)).sub (h2.mul (h.space T hT x))).const_mul (-(κ T) : ℂ)).add
      ((h1.mul h3).mul (h.space T hT x))).congr_deriv ?_
    simp only [B', Pi.mul_apply]
    push_cast
    ring
  have h0 := int_deriv_zero hB hB' (by simp [B, h.right T hT, mode_right])
    (by simp [B, h.left T hT, mode_left])
  have e1 : coef (V' T) k = (∫ x in (-1 : ℝ)..1, B' x) +
      ((κ T * freq k ^ 2 + p₀ T : ℝ) : ℂ) * coef (V T) k + ∫ x in (-1 : ℝ)..1, r x * V T x := by
    rw [coef, coef, ← cint_mul, ← cint_add (hB'.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
      ← cint_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [B', r]
    rw [h.eq T hT x]
    push_cast
    ring
  rw [e1, h0, zero_add, add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun x hx ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have b0 : ‖(mode k x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact abs_mode_le k x
  have b1 : ‖(mode k x : ℂ) * p T x‖ ≤ ε T := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) b0).trans (h.small T hT x hx')
  have b2 : ‖((freq k * cos (k * angle x) : ℝ) : ℂ)‖ ≤ freq k := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (freq_nonneg k)]
    exact mul_le_of_le_one_right (freq_nonneg k) (abs_cos_le_one _)
  have b3 : ‖(q₁ T * x - q₂ T * Complex.I : ℂ)‖ ≤ |q₁ T| + |q₂ T| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have : |x| ≤ 1 := abs_le.mpr hx'
    have := mul_le_of_le_one_right (abs_nonneg (q₁ T)) this
    linarith
  have b4 : ‖(mode k x : ℂ) * q₁ T‖ ≤ |q₁ T| + |q₂ T| := by
    rw [norm_mul, Complex.norm_real (q₁ T), Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) b0).trans (le_add_of_nonneg_right (abs_nonneg _))
  have b5 := mul_le_mul b2 b3 (norm_nonneg _) (freq_nonneg k)
  rw [← norm_mul] at b5
  have b6 := norm_sub_le ((mode k x : ℂ) * p T x)
    ((freq k * cos (k * angle x) : ℝ) * (q₁ T * x - q₂ T * Complex.I) + mode k x * q₁ T)
  have b7 := norm_add_le (((freq k * cos (k * angle x) : ℝ) : ℂ) * (q₁ T * x - q₂ T * Complex.I))
    (mode k x * q₁ T)
  simp only [r]
  rw [slack]
  linarith

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ (f x).re) f'.re x := by
  simpa using (Complex.reCLM.hasFDerivAt (x := f x)).comp_hasDerivAt x hf

theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ (f x).im) f'.im x := by
  simpa using (Complex.imCLM.hasFDerivAt (x := f x)).comp_hasDerivAt x hf

theorem hasDerivAt_sq_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ ‖f x‖ ^ 2) (2 * ((f x).re * f'.re + (f x).im * f'.im)) x := by
  simp only [sq_norm_eq]
  refine (((hasDerivAt_re hf).pow 2).add ((hasDerivAt_im hf).pow 2)).congr_deriv ?_
  push_cast
  ring

/-- **The growth of the energy.** -/
theorem size_growth (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) :
    ∃ e, HasDerivAt (size V) e T ∧
      (2 * κ T - |q₂ T|) * (∫ x in (-1 : ℝ)..1, ‖Vx T x‖ ^ 2) +
        (2 * p₀ T - (2 * ε T + |q₁ T| + |q₂ T|)) * size V T ≤ e := by
  have hV := h.cont_V hT
  have hVx := h.cont_Vx hT
  have hVxx := h.cont_space T hT
  have hp := h.cont_p T hT
  have hV' : Continuous (V' T) := by
    have : V' T = fun x ↦ -(κ T) * Vxx T x + (p₀ T + p T x) * V T x +
      (q₁ T * x - q₂ T * Complex.I) * Vx T x := funext (h.eq T hT)
    rw [this]; fun_prop
  refine ⟨_, hasDerivAt_int (f := fun t x ↦ ‖V t x‖ ^ 2)
    (f' := fun t x ↦ 2 * ((V t x).re * (V' t x).re + (V t x).im * (V' t x).im)) hT
    (fun t ht x ↦ hasDerivAt_sq_norm (h.time t ht x)) ?_
    (fun t ht ↦ by have := h.cont_V ht; fun_prop), ?_⟩
  · have r1 := Complex.continuous_re.comp_continuousOn h.cont_val
    have r2 := Complex.continuous_im.comp_continuousOn h.cont_val
    have r3 := Complex.continuous_re.comp_continuousOn h.cont
    have r4 := Complex.continuous_im.comp_continuousOn h.cont
    exact continuousOn_const.mul ((r1.mul r3).add (r2.mul r4))
  let D : ℝ → ℝ := fun x ↦ -2 * κ T * ((V T x).re * (Vx T x).re + (V T x).im * (Vx T x).im) +
    q₁ T * x * ‖V T x‖ ^ 2
  let D' : ℝ → ℝ := fun x ↦ -2 * κ T * (‖Vx T x‖ ^ 2 +
    ((V T x).re * (Vxx T x).re + (V T x).im * (Vxx T x).im)) + (q₁ T * ‖V T x‖ ^ 2 +
      q₁ T * x * (2 * ((V T x).re * (Vx T x).re + (V T x).im * (Vx T x).im)))
  have hD' : Continuous D' := by fun_prop
  have hD (x : ℝ) : HasDerivAt D (D' x) x := by
    have s1 := h.space T hT x
    have s2 := h.space' T hT x
    refine (((((hasDerivAt_re s1).mul (hasDerivAt_re s2)).add
      ((hasDerivAt_im s1).mul (hasDerivAt_im s2))).const_mul (-2 * κ T)).add
      (((hasDerivAt_id x).const_mul (q₁ T)).mul (hasDerivAt_sq_norm s1))).congr_deriv ?_
    simp only [D', sq_norm_eq, id_eq]
    ring
  have h0 := int_deriv_zero hD hD' (by simp [D, h.right T hT]) (by simp [D, h.left T hT])
  have e1 : (2 * κ T - |q₂ T|) * (∫ x in (-1 : ℝ)..1, ‖Vx T x‖ ^ 2) +
      (2 * p₀ T - (2 * ε T + |q₁ T| + |q₂ T|)) * size V T =
      ∫ x in (-1 : ℝ)..1, ((2 * κ T - |q₂ T|) * ‖Vx T x‖ ^ 2 +
        (2 * p₀ T - (2 * ε T + |q₁ T| + |q₂ T|)) * ‖V T x‖ ^ 2 + D' x) := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (hD'.intervalIntegrable _ _), h0, add_zero,
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, size]
  rw [e1]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x hx ↦ ?_
  have b1 : -ε T ≤ (p T x).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.small T hT x hx))).1
  have b2 : (0 : ℝ) ≤ ‖V T x‖ ^ 2 := by positivity
  have b3 := mul_le_mul_of_nonneg_right b1 b2
  have b4 := mul_le_mul_of_nonneg_right (le_abs_self (q₁ T)) b2
  set w := 2 * ((V T x).re * (Vx T x).im - (V T x).im * (Vx T x).re) with hw
  have b5 : |w| ≤ ‖V T x‖ ^ 2 + ‖Vx T x‖ ^ 2 := by
    rw [sq_norm_eq, sq_norm_eq, abs_le, hw]
    constructor
    · nlinarith [sq_nonneg ((V T x).re + (Vx T x).im), sq_nonneg ((V T x).im - (Vx T x).re)]
    · nlinarith [sq_nonneg ((V T x).re - (Vx T x).im), sq_nonneg ((V T x).im + (Vx T x).re)]
  have b6 : -(|q₂ T| * (‖V T x‖ ^ 2 + ‖Vx T x‖ ^ 2)) ≤ q₂ T * w := by
    have h1 := neg_abs_le (q₂ T * w)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left b5 (abs_nonneg (q₂ T))
    linarith
  have e2 : 2 * ((V T x).re * (V' T x).re + (V T x).im * (V' T x).im) =
      2 * κ T * ‖Vx T x‖ ^ 2 + 2 * (p₀ T + (p T x).re) * ‖V T x‖ ^ 2 - q₁ T * ‖V T x‖ ^ 2 +
        q₂ T * w + D' x := by
    rw [h.eq T hT x]
    simp only [D', hw, sq_norm_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine le_of_le_of_eq ?_ e2.symm
  linarith

end Flow

end MMSE.Two
