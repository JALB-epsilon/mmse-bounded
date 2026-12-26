import Two.Comp
import Two.Parts

/-! The profile of a flow with a winning mode: it is the mode, up to an error of the size of the
variances, and the real part of the error is smaller. The exact rate of the winning component. -/

noncomputable section
open MeasureTheory Real Set Filter Topology

namespace MMSE.Two

variable {V V' Vx Vxx p : ℝ → ℝ → ℂ} {κ p₀ q₁ q₂ ε : ℝ → ℝ} {T₀ T : ℝ} {u : ℝ → ℂ}

/-- The part of the equation of a component that comes from the potential. -/
theorem Flow.coef_split (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (k : ℕ) :
    ‖coef (V' T) k - ((κ T * freq k ^ 2 + p₀ T : ℝ) : ℂ) * coef (V T) k -
      ∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * V T x)‖ ≤
      ((freq k + 1) * (|q₁ T| + |q₂ T|)) * ∫ x in (-1 : ℝ)..1, ‖V T x‖ := by
  have hV := h.cont_V hT
  have hVx := h.cont_Vx hT
  have hVxx := h.cont_space T hT
  have hp := h.cont_p T hT
  have hmc := continuous_mode k
  have hac : Continuous angle := by unfold angle; fun_prop
  let r : ℝ → ℂ := fun x ↦
    -((freq k * cos (k * angle x) : ℝ) * (q₁ T * x - q₂ T * Complex.I) + mode k x * q₁ T)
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
      ((κ T * freq k ^ 2 + p₀ T : ℝ) : ℂ) * coef (V T) k +
        (∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * V T x)) + ∫ x in (-1 : ℝ)..1, r x * V T x := by
    rw [coef, coef, ← cint_mul, ← cint_add (hB'.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
      ← cint_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      ← cint_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [B', r]
    rw [h.eq T hT x]
    push_cast
    ring
  rw [e1, h0, zero_add, add_assoc, add_sub_cancel_left, add_sub_cancel_left,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun x hx ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have b0 : ‖(mode k x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact abs_mode_le k x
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
  have b7 := norm_add_le (((freq k * cos (k * angle x) : ℝ) : ℂ) * (q₁ T * x - q₂ T * Complex.I))
    (mode k x * q₁ T)
  simp only [r]
  rw [norm_neg]
  linarith

theorem int_mode_sq {j : ℕ} (hj : 1 ≤ j) : ∫ x in (-1 : ℝ)..1, mode j x ^ 2 = 1 := by
  have hf : freq j ≠ 0 := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    unfold freq; positivity
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x / 2 - sin (2 * (j * angle x)) / (4 * freq j))
      (mode j x ^ 2) x := by
    have h1 := (hasDerivAt_angle j x).const_mul 2
    refine (((hasDerivAt_id x).div_const 2).sub (h1.sin.div_const (4 * freq j))).congr_deriv ?_
    rw [mode, Real.sin_sq_eq_half_sub]
    field_simp
    ring
  have hc : Continuous fun x ↦ mode j x ^ 2 := (continuous_mode j).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable _ _)]
  have e1 : sin (2 * (j * angle 1)) = 0 := by
    have : 2 * ((j : ℝ) * angle 1) = ((2 * j : ℕ) : ℝ) * π := by unfold angle; push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have e2 : sin (2 * (j * angle (-1))) = 0 := by simp [angle]
  simp only [e1, e2, zero_div, sub_zero]
  norm_num

/-- The sum of the squares of the inverse distances to an index. -/
def inv2 (j : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1 - j) ^ 2

theorem summable_inv2 (j : ℕ) : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1 - j) ^ 2 := by
  have h1 : Summable fun n : ℤ ↦ 1 / (n : ℝ) ^ 2 := Real.summable_one_div_int_pow.mpr (by norm_num)
  have h2 : Function.Injective fun k : ℕ ↦ (k : ℤ) + 1 - j := fun a b h ↦ by
    simp only at h; omega
  refine (h1.comp_injective h2).congr fun k ↦ ?_
  simp only [Function.comp]
  push_cast
  rfl

theorem inv2_nonneg (j : ℕ) : 0 ≤ inv2 j := tsum_nonneg fun k ↦ by positivity

/-- The energy outside of a mode, from the bounds of the components. -/
theorem rest_energy (hu : Continuous u) {j : ℕ} (hj : 1 ≤ j) (h1 : coef u j = 1) {B : ℝ}
    (hB : ∀ k, k ≠ j → ‖coef u k‖ ≤ B * (1 / |(k : ℝ) - j|)) :
    ∫ x in (-1 : ℝ)..1, ‖u x - mode j x‖ ^ 2 ≤ inv2 j * B ^ 2 := by
  have hm := continuous_mode j
  have e1 : ∫ x in (-1 : ℝ)..1, ‖u x - mode j x‖ ^ 2 = (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) - 1 := by
    have h2 : (∫ x in (-1 : ℝ)..1, mode j x * (u x).re) = 1 := by
      have h3 := congrArg Complex.re h1
      rw [coef, Complex.one_re, cint_re (by fun_prop)] at h3
      refine Eq.trans ?_ h3
      exact intervalIntegral.integral_congr fun x _ ↦ (Complex.re_ofReal_mul _ _).symm
    have h5 (x : ℝ) : ‖u x - mode j x‖ ^ 2 = ‖u x‖ ^ 2 - 2 * (mode j x * (u x).re) + mode j x ^ 2 := by
      rw [Flow.sq_norm_eq, Flow.sq_norm_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [h5]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, h2,
      int_mode_sq hj]
    ring
  have hs := parseval hu
  have h2 := hs.tsum_eq
  have h3 := hs.summable.tsum_eq_add_tsum_ite (j - 1)
  have ej : j - 1 + 1 = j := by omega
  rw [h2, ej, h1, norm_one, one_pow] at h3
  have h4 : (∑' k, ite (k = j - 1) 0 (‖coef u (k + 1)‖ ^ 2)) ≤ inv2 j * B ^ 2 := by
    rw [inv2, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ((summable_inv2 j).mul_right _)
    · split_ifs with hk
      · positivity
      · have h5 := hB (k + 1) (by omega)
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        refine h6.trans (le_of_eq ?_)
        rw [mul_pow, div_pow, sq_abs]
        push_cast
        ring
    · refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hs.summable
      · split_ifs <;> positivity
      · split_ifs
        · positivity
        · exact le_rfl
  rw [e1, h3]
  linarith

/-- Different modes are orthogonal. -/
theorem coef_mode {j k : ℕ} (hj : 1 ≤ j) (h : k ≠ j) : coef (fun x ↦ (mode j x : ℂ)) k = 0 := by
  have hu (x : ℝ) : HasDerivAt (fun x ↦ (mode k x * (freq j * cos (j * angle x)) -
      freq k * cos (k * angle x) * mode j x)) ((freq k ^ 2 - freq j ^ 2) * (mode k x * mode j x)) x := by
    have a1 := (hasDerivAt_angle k x).sin
    have a2 := (hasDerivAt_angle k x).cos
    have b1 := (hasDerivAt_angle j x).sin
    have b2 := (hasDerivAt_angle j x).cos
    refine ((a1.mul (b2.const_mul (freq j))).sub ((a2.const_mul (freq k)).mul b1)).congr_deriv ?_
    simp only [mode]
    ring
  have hmk := continuous_mode k
  have hmj := continuous_mode j
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1) (fun x _ ↦ hu x)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [mode_right, mode_left, mode_right, mode_left, intervalIntegral.integral_const_mul] at h1
  simp only [zero_mul, mul_zero, sub_zero] at h1
  have hne : freq k ^ 2 - freq j ^ 2 ≠ 0 := by
    have hd := one_le_dist h
    have hf := freq_nonneg k
    have hpos : 0 < (freq k + 1) * |(k : ℝ) - j| := by positivity
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have := freq_gap' hlt
      linarith
    · have := freq_gap hj hgt
      linarith
  have h2 := (mul_eq_zero.mp h1).resolve_left hne
  have h3 : coef (fun x ↦ (mode j x : ℂ)) k = ((∫ x in (-1 : ℝ)..1, mode k x * mode j x : ℝ) : ℂ) := by
    rw [← cint_real, coef]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast
    rfl
  rw [h3, h2, Complex.ofReal_zero]

/-- The mean size of a function near a mode. -/
theorem mean_rest (hu : Continuous u) {j : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∫ x in (-1 : ℝ)..1, ‖u x - mode j x‖ ^ 2 ≤ D ^ 2) :
    ∫ x in (-1 : ℝ)..1, ‖u x - mode j x‖ ≤ 2 * D := by
  have hm := continuous_mode j
  have h1 := sq_int_le (u := fun x ↦ u x - mode j x) (by fun_prop)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith

/-- The hypotheses on a flow whose coefficients are controlled by a slowly varying function. -/
structure Tame (V V' Vx Vxx p : ℝ → ℝ → ℂ) (κ p₀ q₁ q₂ ε : ℝ → ℝ) (T₀ : ℝ) (v Γ : ℝ → ℝ)
    (κ₀ C : ℝ) (j : ℕ) : Prop where
  flow : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀
  slow : Slow v
  pos : 0 < κ₀
  nonneg : 0 < C
  index : 1 ≤ j
  prim : ∀ᶠ T in atTop, HasDerivAt Γ (κ T) T ∧ κ₀ ≤ κ T
  size_pos : ∀ T, T₀ < T → 0 < size V T
  wins : Tendsto (fun T ↦ ‖coef (V T) j‖ ^ 2 / size V T) atTop (𝓝 1)
  bound : ∀ᶠ T in atTop, ε T ≤ C * v T
  drift : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, |q₁ T| + |q₂ T| ≤ η * v T
  real : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, ∀ x ∈ Icc (-1 : ℝ) 1, |(p T x).re| ≤ η * v T

/-- The remainder in the equation of a component. -/
def Tame.rem (V V' : ℝ → ℝ → ℂ) (κ p₀ : ℝ → ℝ) (k : ℕ) (T : ℝ) : ℂ :=
  coef (V' T) k - ((κ T * freq k ^ 2 + p₀ T : ℝ) : ℂ) * coef (V T) k

/-- The force in the equation of a quotient of components. -/
def Tame.force (V V' : ℝ → ℝ → ℂ) (κ p₀ : ℝ → ℝ) (j k : ℕ) (T : ℝ) : ℂ :=
  Tame.rem V V' κ p₀ k T / coef (V T) j -
    coef (V T) k / coef (V T) j * (Tame.rem V V' κ p₀ j T / coef (V T) j)

section tame
variable {v Γ : ℝ → ℝ} {κ₀ C : ℝ} {j : ℕ}

/-- Late times: the winning component is not zero and dominates the mean size. -/
theorem Tame.late (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) :
    ∀ᶠ T in atTop, T₀ < T ∧ coef (V T) j ≠ 0 ∧
      (∫ x in (-1 : ℝ)..1, ‖V T x‖) ≤ 2 * ‖coef (V T) j‖ ∧ 0 < v T := by
  filter_upwards [h.wins.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_gt_atTop T₀, h.slow.pos] with T h1 hT hv
  have h2 := h.size_pos T hT
  rw [lt_div_iff₀ h2] at h1
  refine ⟨hT, fun h3 ↦ ?_, (abs_le_of_sq_le_sq' ?_ (by positivity)).2, hv⟩
  · rw [h3, norm_zero] at h1
    linarith
  · have h3 := sq_int_le (h.flow.cont_V hT)
    have h5 : ∫ x in (-1 : ℝ)..1, ‖V T x‖ ^ 2 = size V T := rfl
    rw [h5] at h3
    nlinarith

/-- The equation of a quotient of components. -/
theorem Tame.quot (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) (hT : T₀ < T)
    (h0 : coef (V T) j ≠ 0) (k : ℕ) : HasDerivAt (fun T ↦ coef (V T) k / coef (V T) j)
      (((κ T * (freq k ^ 2 - freq j ^ 2) : ℝ) : ℂ) * (coef (V T) k / coef (V T) j) +
        Tame.force V V' κ p₀ j k T) T := by
  refine ((h.flow.hasDerivAt_coef hT k).div (h.flow.hasDerivAt_coef hT j) h0).congr_deriv ?_
  rw [Tame.force, Tame.rem, Tame.rem]
  push_cast
  field_simp
  ring

/-- The remainder is of the size of the variances. -/
theorem Tame.rem_le (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) :
    ∀ᶠ T in atTop, ∀ k, ‖Tame.rem V V' κ p₀ k T / coef (V T) j‖ ≤ 4 * C * (freq k + 1) * v T := by
  filter_upwards [h.late, h.bound, h.drift C h.nonneg] with T ⟨hT, h0, h1, hv⟩ h2 h3 k
  have hf := freq_nonneg k
  have hC := h.nonneg
  have hM := norm_pos_iff.mpr h0
  have hI : 0 ≤ ∫ x in (-1 : ℝ)..1, ‖V T x‖ :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ norm_nonneg _
  rw [norm_div, div_le_iff₀ hM]
  refine (h.flow.coef_near hT k).trans ?_
  have h4 : slack q₁ q₂ ε k T ≤ 2 * C * (freq k + 1) * v T := by
    rw [slack]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ freq k + 1)
    have h6 : 0 ≤ C * freq k * v T := by positivity
    linarith
  calc _ ≤ 2 * C * (freq k + 1) * v T * (2 * ‖coef (V T) j‖) := mul_le_mul h4 h1 hI (by positivity)
    _ = _ := by ring

theorem Tame.quot_le (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) :
    ∀ᶠ T in atTop, ∀ k, ‖coef (V T) k / coef (V T) j‖ ≤ 2 := by
  filter_upwards [h.late] with T ⟨hT, h0, h1, _⟩ k
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h0)]
  exact (norm_coef_le (h.flow.cont_V hT) k).trans h1

/-- The components in terms of the normalized flow. -/
theorem coef_div (V : ℝ → ℝ → ℂ) (T : ℝ) (j k : ℕ) :
    coef (fun x ↦ V T x / coef (V T) j) k = coef (V T) k / coef (V T) j := coef_quot _ _ _

/-- **The profile.** The normalized flow is the winning mode up to an error of the size of the
variances. -/
theorem Tame.profile (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) :
    ∃ D, 0 < D ∧ ∀ᶠ T in atTop,
      ∫ x in (-1 : ℝ)..1, ‖V T x / coef (V T) j - mode j x‖ ^ 2 ≤ (D * v T) ^ 2 := by
  have hC := h.nonneg
  have hκ := h.pos
  have hfj := freq_nonneg j
  set β := 4 * C + 8 * C * (freq j + 1) with hβ
  have hβ0 : 0 < β := by positivity
  have force : ∀ᶠ T in atTop, ∀ k, ‖Tame.force V V' κ p₀ j k T‖ ≤ β * (freq k + 1) * v T := by
    filter_upwards [h.rem_le, h.quot_le, h.late] with T h1 h2 ⟨_, _, _, hv⟩ k
    have hf := freq_nonneg k
    rw [Tame.force]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h3 := mul_le_mul (h2 k) (h1 j) (norm_nonneg _) zero_le_two
    have h4 : 0 ≤ C * (freq j + 1) * freq k * v T := by positivity
    have h5 := h1 k
    rw [hβ]
    linarith
  have all : ∀ᶠ T in atTop, ∀ k, k ≠ j →
      HasDerivAt (fun T ↦ coef (V T) k / coef (V T) j)
        (((κ T * (freq k ^ 2 - freq j ^ 2) : ℝ) : ℂ) * (coef (V T) k / coef (V T) j) +
          Tame.force V V' κ p₀ j k T) T := by
    filter_upwards [h.late] with T ⟨hT, h0, _, _⟩ k _ using h.quot hT h0 k
  have hre := comp_bound h.pos h.slow h.prim h.index
    (x := fun k T ↦ (coef (V T) k / coef (V T) j).re) (f := fun k T ↦ (Tame.force V V' κ p₀ j k T).re)
    hβ0 (by
      filter_upwards [all, force, h.quot_le] with T h1 h2 h3 k hk
      refine ⟨(Flow.hasDerivAt_re (h1 k hk)).congr_deriv ?_, (Complex.abs_re_le_norm _).trans (h2 k),
        (Complex.abs_re_le_norm _).trans (h3 k)⟩
      rw [Complex.add_re, Complex.re_ofReal_mul])
  have him := comp_bound h.pos h.slow h.prim h.index
    (x := fun k T ↦ (coef (V T) k / coef (V T) j).im) (f := fun k T ↦ (Tame.force V V' κ p₀ j k T).im)
    hβ0 (by
      filter_upwards [all, force, h.quot_le] with T h1 h2 h3 k hk
      refine ⟨(Flow.hasDerivAt_im (h1 k hk)).congr_deriv ?_, (Complex.abs_im_le_norm _).trans (h2 k),
        (Complex.abs_im_le_norm _).trans (h3 k)⟩
      rw [Complex.add_im, Complex.im_ofReal_mul])
  have hS := inv2_nonneg j
  refine ⟨(inv2 j + 1) * (8 * β / κ₀), by positivity, ?_⟩
  filter_upwards [hre, him, h.late] with T h1 h2 ⟨hT, h0, _, hv⟩
  have hV := h.flow.cont_V hT
  refine (rest_energy (u := fun x ↦ V T x / coef (V T) j) (B := 8 * β / κ₀ * v T) (by fun_prop) h.index
    (by rw [coef_div, div_self h0]) fun k hk ↦ ?_).trans ?_
  · rw [coef_div]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h1 k hk) (h2 k hk)).trans
      (le_of_eq ?_))
    ring
  · have h3 : inv2 j ≤ (inv2 j + 1) ^ 2 := by nlinarith
    calc _ ≤ (inv2 j + 1) ^ 2 * (8 * β / κ₀ * v T) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = _ := by ring

/-- The remainder in terms of the normalized flow. -/
theorem Tame.rem_split (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) :
    ∀ᶠ T in atTop, ∀ k, ‖Tame.rem V V' κ p₀ k T / coef (V T) j -
      ∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * (V T x / coef (V T) j))‖ ≤
        2 * (freq k + 1) * (|q₁ T| + |q₂ T|) := by
  filter_upwards [h.late] with T ⟨hT, h0, h1, _⟩ k
  have hf := freq_nonneg k
  have hM := norm_pos_iff.mpr h0
  have e : ∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * (V T x / coef (V T) j)) =
      (∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * V T x)) / coef (V T) j := by
    rw [div_eq_inv_mul, ← cint_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only
    rw [div_eq_mul_inv]; ring
  rw [e, ← sub_div, norm_div, div_le_iff₀ hM]
  refine (h.flow.coef_split hT k).trans ?_
  calc _ ≤ (freq k + 1) * (|q₁ T| + |q₂ T|) * (2 * ‖coef (V T) j‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **The real part of the error is smaller.** -/
theorem Tame.profile_re (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop,
      ∫ x in (-1 : ℝ)..1, ((V T x / coef (V T) j).re - mode j x) ^ 2 ≤ (η * v T) ^ 2 := by
  have hC := h.nonneg
  have hκ := h.pos
  have hfj := freq_nonneg j
  have hS := inv2_nonneg j
  obtain ⟨D, hD, hprof⟩ := h.profile
  -- the size of the force
  set β := η * κ₀ / (4 * (inv2 j + 1)) with hβ
  have hβ0 : 0 < β := by positivity
  have lim1 : ∀ᶠ T in atTop, 2 * C * D * v T ≤ β / 4 := by
    have h1 : Tendsto (fun T ↦ 2 * C * D * v T) atTop (𝓝 0) := by
      simpa using h.slow.lim.const_mul (2 * C * D)
    exact (h1.eventually (gt_mem_nhds (by positivity))).mono fun T h ↦ h.le
  have small : ∀ᶠ T in atTop, ∀ k, k ≠ j → ‖coef (V T) k / coef (V T) j‖ ≤ 2 * D * v T := by
    filter_upwards [hprof, h.late] with T h1 ⟨hT, h0, _, hv⟩ k hk
    have hV := h.flow.cont_V hT
    have hm := continuous_mode j
    have hmk := continuous_mode k
    have h2 := mean_rest (u := fun x ↦ V T x / coef (V T) j) (by fun_prop) (by positivity) h1
    have h3 := norm_coef_le (u := fun x ↦ V T x / coef (V T) j - mode j x) (by fun_prop) k
    have h4 : coef (fun x ↦ V T x / coef (V T) j - mode j x) k = coef (V T) k / coef (V T) j -
        coef (fun x ↦ (mode j x : ℂ)) k := by
      rw [← coef_div]
      exact coef_sub (by fun_prop) (by fun_prop) k
    rw [h4, coef_mode h.index hk, sub_zero] at h3
    linarith
  have force : ∀ᶠ T in atTop, ∀ k, k ≠ j →
      |(Tame.force V V' κ p₀ j k T).re| ≤ β * (freq k + 1) * v T := by
    filter_upwards [h.rem_le, h.rem_split, small, hprof, h.late, h.bound,
      h.drift (β / 8) (by positivity), h.real (β / 8) (by positivity), lim1,
      h.slow.lim.eventually (gt_mem_nhds (show 0 < β / (32 * C * D * (freq j + 1)) by positivity))]
      with T g1 g2 g3 g4 ⟨hT, h0, h1, hv⟩ g5 g6 g7 g8 g9 k hk
    have hf := freq_nonneg k
    have hV := h.flow.cont_V hT
    have hp := h.flow.cont_p T hT
    have hmk := continuous_mode k
    have hmj := continuous_mode j
    set u : ℝ → ℂ := fun x ↦ V T x / coef (V T) j with hu
    have huc : Continuous u := by fun_prop
    have hM := norm_pos_iff.mpr h0
    have hu1 : ∫ x in (-1 : ℝ)..1, ‖u x‖ ≤ 2 := by
      have e : ∫ x in (-1 : ℝ)..1, ‖u x‖ = (∫ x in (-1 : ℝ)..1, ‖V T x‖) / ‖coef (V T) j‖ := by
        rw [← intervalIntegral.integral_div]
        exact intervalIntegral.integral_congr fun x _ ↦ norm_div _ _
      rw [e, div_le_iff₀ hM]; exact h1
    have hu2 := mean_rest huc (by positivity) g4
    -- the potential term
    have t1 : |(∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * u x)).re| ≤ β / 2 * v T := by
      have e' : (∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * (p T x * u x)).re =
          ∫ x in (-1 : ℝ)..1, ((mode k x : ℂ) * (p T x * u x)).re := cint_re (by fun_prop) _ _
      rw [e', ← Real.norm_eq_abs]
      have b : ‖∫ x in (-1 : ℝ)..1, ((mode k x : ℂ) * (p T x * u x)).re‖ ≤
          ∫ x in (-1 : ℝ)..1, (β / 8 * v T * ‖u x‖ + C * v T * ‖u x - mode j x‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
          (Eventually.of_forall fun x hx ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
        have hx' := Ioc_subset_Icc_self hx
        have b1 := g7 x hx'
        have b2 : |(p T x).im| ≤ C * v T :=
          (Complex.abs_im_le_norm _).trans ((h.flow.small T hT x hx').trans g5)
        have b3 : |(u x).im| ≤ ‖u x - mode j x‖ := by
          have := Complex.abs_im_le_norm (u x - mode j x)
          simpa using this
        have b4 := Complex.abs_re_le_norm (u x)
        rw [Complex.re_ofReal_mul, Real.norm_eq_abs, abs_mul, Complex.mul_re]
        refine (mul_le_of_le_one_left (abs_nonneg _) (abs_mode_le k x)).trans ((abs_sub _ _).trans ?_)
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul b1 b4 (abs_nonneg _) (by positivity))
          (mul_le_mul b2 b3 (abs_nonneg _) (by positivity))
      refine b.trans ?_
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have c1 := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ β / 8 * v T)
      have c2 := mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ C * v T)
      have c3 := mul_le_mul_of_nonneg_right g8 hv.le
      linarith
    have t2 := (Complex.abs_re_le_norm _).trans (g2 k)
    rw [Complex.sub_re] at t2
    have t3 : 2 * (freq k + 1) * (|q₁ T| + |q₂ T|) ≤ β / 4 * (freq k + 1) * v T := by
      have := mul_le_mul_of_nonneg_left g6 (by positivity : 0 ≤ 2 * (freq k + 1))
      linarith
    have t4 : ‖coef (V T) k / coef (V T) j * (Tame.rem V V' κ p₀ j T / coef (V T) j)‖ ≤ β / 4 * v T := by
      rw [norm_mul]
      refine (mul_le_mul (g3 k hk) (g1 j) (norm_nonneg _) (by positivity)).trans ?_
      have c4 : 32 * C * D * (freq j + 1) * v T ≤ β := by
        rw [lt_div_iff₀ (by positivity)] at g9
        linarith
      have c5 := mul_le_mul_of_nonneg_right c4 hv.le
      linarith
    have t5 := (Complex.abs_re_le_norm _).trans t4
    rw [Tame.force, Complex.sub_re]
    have t6 : 0 ≤ β * freq k * v T := by positivity
    rw [abs_le] at t1 t2 t5 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t5.1, t5.2]
  have hre := comp_bound h.pos h.slow h.prim h.index
    (x := fun k T ↦ (coef (V T) k / coef (V T) j).re) (f := fun k T ↦ (Tame.force V V' κ p₀ j k T).re)
    hβ0 (by
      filter_upwards [h.late, force, h.quot_le] with T ⟨hT, h0, _, _⟩ h2 h3 k hk
      refine ⟨(Flow.hasDerivAt_re (h.quot hT h0 k)).congr_deriv ?_, h2 k hk,
        (Complex.abs_re_le_norm _).trans (h3 k)⟩
      rw [Complex.add_re, Complex.re_ofReal_mul])
  filter_upwards [hre, h.late] with T h1 ⟨hT, h0, _, hv⟩
  have hV := h.flow.cont_V hT
  have hcr : Continuous fun x ↦ (V T x / coef (V T) j).re := Complex.continuous_re.comp (by fun_prop)
  have ec (k : ℕ) : coef (fun x ↦ (((V T x / coef (V T) j).re : ℝ) : ℂ)) k =
      ((coef (V T) k / coef (V T) j).re : ℝ) := by
    have hmk := continuous_mode k
    have e' : (coef (fun x ↦ V T x / coef (V T) j) k).re =
        ∫ x in (-1 : ℝ)..1, ((mode k x : ℂ) * (V T x / coef (V T) j)).re :=
      cint_re (f := fun x ↦ (mode k x : ℂ) * (V T x / coef (V T) j)) (by fun_prop) _ _
    rw [← coef_div, e', ← cint_real, coef]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only
    rw [Complex.re_ofReal_mul]
    push_cast
    rfl
  have h2 := rest_energy (u := fun x ↦ (((V T x / coef (V T) j).re : ℝ) : ℂ))
    (B := 4 * β / κ₀ * v T) (by fun_prop) h.index (by rw [ec, div_self h0]; simp) fun k hk ↦ by
      rw [ec, Complex.norm_real, Real.norm_eq_abs]
      refine (h1 k hk).trans (le_of_eq ?_)
      ring
  have e2 : ∫ x in (-1 : ℝ)..1, ((V T x / coef (V T) j).re - mode j x) ^ 2 =
      ∫ x in (-1 : ℝ)..1, ‖(((V T x / coef (V T) j).re : ℝ) : ℂ) - mode j x‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e2]
  refine h2.trans ?_
  have e3 : 4 * β / κ₀ * v T = η * v T / (inv2 j + 1) := by rw [hβ]; field_simp
  rw [e3, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith

/-- **The rate of the winning component**, up to the square of the variances. -/
theorem Tame.rate (h : Tame V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀ v Γ κ₀ C j) :
    ∃ D, 0 < D ∧ ∀ᶠ T in atTop, ∃ m, HasDerivAt (fun T ↦ Real.log ‖coef (V T) j‖) m T ∧
      |m - (κ T * freq j ^ 2 + p₀ T + ∫ x in (-1 : ℝ)..1, mode j x ^ 2 * (p T x).re)| ≤
        D * v T ^ 2 + 2 * (freq j + 1) * (|q₁ T| + |q₂ T|) := by
  have hC := h.nonneg
  obtain ⟨D, hD, hprof⟩ := h.profile
  refine ⟨2 * C * D, by positivity, ?_⟩
  filter_upwards [hprof, h.rem_split, h.late, h.bound] with T g4 g2 ⟨hT, h0, h1, hv⟩ g5
  have hV := h.flow.cont_V hT
  have hp := h.flow.cont_p T hT
  have hmj := continuous_mode j
  have hM := norm_pos_iff.mpr h0
  set u : ℝ → ℂ := fun x ↦ V T x / coef (V T) j with hu
  have huc : Continuous u := by fun_prop
  have hu2 := mean_rest huc (by positivity) g4
  refine ⟨(coef (V' T) j / coef (V T) j).re, ?_, ?_⟩
  · have h2 := Flow.hasDerivAt_sq_norm (h.flow.hasDerivAt_coef hT j)
    have h3 := (h2.log (by positivity)).div_const 2
    have e (t : ℝ) : Real.log (‖coef (V t) j‖ ^ 2) / 2 = Real.log ‖coef (V t) j‖ := by
      rw [Real.log_pow]; push_cast; ring
    simp only [e] at h3
    refine h3.congr_deriv ?_
    rw [Complex.div_re, ← Complex.sq_norm]
    field_simp
  · have e1 : coef (V' T) j / coef (V T) j = ((κ T * freq j ^ 2 + p₀ T : ℝ) : ℂ) +
        Tame.rem V V' κ p₀ j T / coef (V T) j := by
      rw [Tame.rem, sub_div, mul_div_assoc, div_self h0]; ring
    have e2 : ∫ x in (-1 : ℝ)..1, (mode j x : ℂ) * (p T x * u x) =
        (∫ x in (-1 : ℝ)..1, (mode j x : ℂ) * (p T x * mode j x)) +
          ∫ x in (-1 : ℝ)..1, (mode j x : ℂ) * (p T x * (u x - mode j x)) := by
      rw [← cint_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    have e3 : (∫ x in (-1 : ℝ)..1, (mode j x : ℂ) * (p T x * mode j x)).re =
        ∫ x in (-1 : ℝ)..1, mode j x ^ 2 * (p T x).re := by
      have e' : (∫ x in (-1 : ℝ)..1, (mode j x : ℂ) * (p T x * mode j x)).re =
          ∫ x in (-1 : ℝ)..1, ((mode j x : ℂ) * (p T x * mode j x)).re := cint_re (by fun_prop) _ _
      rw [e']
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only
      rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal]; ring
    have e4 : ‖∫ x in (-1 : ℝ)..1, (mode j x : ℂ) * (p T x * (u x - mode j x))‖ ≤
        C * v T * (2 * (D * v T)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu2 (by positivity))
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun x hx ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (by positivity) (abs_mode_le j x)).trans ?_
      exact mul_le_mul_of_nonneg_right ((h.flow.small T hT x (Ioc_subset_Icc_self hx)).trans g5)
        (norm_nonneg _)
    have e5 := (Complex.abs_re_le_norm _).trans (g2 j)
    have e6 := (Complex.abs_re_le_norm _).trans e4
    rw [Complex.sub_re, e2, Complex.add_re, e3] at e5
    rw [e1, Complex.add_re, Complex.ofReal_re]
    rw [abs_le] at e5 e6 ⊢
    constructor <;> linarith [e5.1, e5.2, e6.1, e6.2]

end tame

end MMSE.Two
