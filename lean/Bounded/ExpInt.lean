import Bounded.Split
import Bounded.Heat
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exponential integrals against a law with bounded support are holomorphic in time and space
and solve heat equations. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {K : ℝ} {a : ℝ → ℂ} {p q : ℝ → ℝ}

/-- Integral of `a x * exp (t * p x + z * q x)`. -/
def expInt (μ : Measure ℝ) (a : ℝ → ℂ) (p q : ℝ → ℝ) (t z : ℂ) : ℂ :=
  ∫ x, a x * Complex.exp (t * p x + z * q x) ∂μ

theorem exists_bounds (ha : Continuous a) (hp : Continuous p) (hq : Continuous q) (K : ℝ) :
    ∃ A P Q : ℝ, 0 ≤ A ∧ 0 ≤ P ∧ 0 ≤ Q ∧ ∀ x, |x| ≤ K → ‖a x‖ ≤ A ∧ |p x| ≤ P ∧ |q x| ≤ Q := by
  have hc := isCompact_Icc (a := -K) (b := K)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨P, hP⟩ := hc.exists_bound_of_continuousOn hp.continuousOn
  obtain ⟨Q, hQ⟩ := hc.exists_bound_of_continuousOn hq.continuousOn
  exact ⟨max A 0, max P 0, max Q 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun x hx ↦ ⟨(hA x (abs_le.mp hx)).trans (le_max_left _ _),
      (hP x (abs_le.mp hx)).trans (le_max_left _ _), (hQ x (abs_le.mp hx)).trans (le_max_left _ _)⟩⟩

theorem norm_term_le {A P Q T Z x : ℝ} {t z : ℂ} (hA : 0 ≤ A) (hT : ‖t‖ ≤ T) (hZ : ‖z‖ ≤ Z)
    (hx : ‖a x‖ ≤ A ∧ |p x| ≤ P ∧ |q x| ≤ Q) :
    ‖a x * Complex.exp (t * p x + z * q x)‖ ≤ A * exp (T * P + Z * Q) := by
  have hT0 := (norm_nonneg t).trans hT
  have hZ0 := (norm_nonneg z).trans hZ
  rw [norm_mul]
  refine mul_le_mul hx.1 ?_ (norm_nonneg _) hA
  refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ((norm_add_le _ _).trans ?_))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hT hx.2.1 (abs_nonneg _) hT0)
    (mul_le_mul hZ hx.2.2 (abs_nonneg _) hZ0)

theorem continuous_term (ha : Continuous a) (hp : Continuous p) (hq : Continuous q) (t z : ℂ) :
    Continuous fun x : ℝ ↦ a x * Complex.exp (t * p x + z * q x) := by fun_prop

theorem integrable_term (hK : ∀ᵐ x ∂μ, |x| ≤ K) (ha : Continuous a) (hp : Continuous p)
    (hq : Continuous q) (t z : ℂ) :
    Integrable (fun x : ℝ ↦ a x * Complex.exp (t * p x + z * q x)) μ := by
  obtain ⟨A, P, Q, hA, -, -, hb⟩ := exists_bounds ha hp hq K
  exact Integrable.of_bound (continuous_term ha hp hq t z).aestronglyMeasurable _
    (hK.mono fun x hx ↦ norm_term_le hA le_rfl le_rfl (hb x hx))

theorem hasDerivAt_expInt_space (hK : ∀ᵐ x ∂μ, |x| ≤ K) (ha : Continuous a) (hp : Continuous p)
    (hq : Continuous q) (t z : ℂ) :
    HasDerivAt (expInt μ a p q t) (expInt μ (fun x ↦ a x * q x) p q t z) z := by
  have ha' : Continuous fun x : ℝ ↦ a x * q x := by fun_prop
  obtain ⟨A, P, Q, hA, -, -, hb⟩ := exists_bounds ha' hp hq K
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z x ↦ a x * Complex.exp (t * p x + z * q x))
    (F' := fun z x ↦ a x * q x * Complex.exp (t * p x + z * q x))
    (bound := fun _ ↦ A * exp (‖t‖ * P + (‖z‖ + 1) * Q)) (ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w ↦ (continuous_term ha hp hq t w).aestronglyMeasurable)
    (integrable_term hK ha hp hq t z) (continuous_term ha' hp hq t z).aestronglyMeasurable
    (hK.mono fun x hx w hw ↦ norm_term_le (a := fun x ↦ a x * q x) hA le_rfl ?_ (hb x hx))
    (integrable_const _) (Eventually.of_forall fun x w _ ↦ ?_)).2
  · have h1 := norm_le_norm_add_norm_sub' w z
    have h2 := mem_ball_iff_norm.mp hw
    linarith
  · have h1 : HasDerivAt (fun w : ℂ ↦ t * p x + w * q x) (1 * q x) w :=
      ((hasDerivAt_id w).mul_const _).const_add _
    exact (h1.cexp.const_mul (a x)).congr_deriv (by ring)

theorem expInt_swap (μ : Measure ℝ) (a : ℝ → ℂ) (p q : ℝ → ℝ) (t z : ℂ) :
    expInt μ a p q t z = expInt μ a q p z t := by
  unfold expInt; simp only [add_comm]

theorem hasDerivAt_expInt_time (hK : ∀ᵐ x ∂μ, |x| ≤ K) (ha : Continuous a) (hp : Continuous p)
    (hq : Continuous q) (t z : ℂ) :
    HasDerivAt (fun s ↦ expInt μ a p q s z) (expInt μ (fun x ↦ a x * p x) p q t z) t := by
  have h := hasDerivAt_expInt_space (μ := μ) hK ha hq hp z t
  rw [← expInt_swap] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ expInt_swap μ a p q s z)

theorem continuous_expInt (hK : ∀ᵐ x ∂μ, |x| ≤ K) (ha : Continuous a) (hp : Continuous p)
    (hq : Continuous q) : Continuous fun w : ℂ × ℂ ↦ expInt μ a p q w.1 w.2 := by
  obtain ⟨A, P, Q, hA, -, -, hb⟩ := exists_bounds ha hp hq K
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
  refine continuousAt_of_dominated (F := fun (w : ℂ × ℂ) (x : ℝ) ↦
      a x * Complex.exp (w.1 * p x + w.2 * q x))
    (bound := fun _ ↦ A * exp ((‖w₀.1‖ + 1) * P + (‖w₀.2‖ + 1) * Q))
    (Eventually.of_forall fun w ↦ (continuous_term ha hp hq w.1 w.2).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun x ↦ by fun_prop)
  filter_upwards [ball_mem_nhds w₀ one_pos] with w hw
  have h2 := mem_ball_iff_norm.mp hw
  refine hK.mono fun x hx ↦ norm_term_le hA ?_ ?_ (hb x hx)
  · have h1 := norm_le_norm_add_norm_sub' w.1 w₀.1
    have h3 : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := norm_fst_le (w - w₀)
    linarith
  · have h1 := norm_le_norm_add_norm_sub' w.2 w₀.2
    have h3 : ‖w.2 - w₀.2‖ ≤ ‖w - w₀‖ := norm_snd_le (w - w₀)
    linarith

theorem joint_expInt (hK : ∀ᵐ x ∂μ, |x| ≤ K) (ha : Continuous a) (hp : Continuous p)
    (hq : Continuous q) : Joint (expInt μ a p q) univ univ :=
  ⟨(continuous_expInt hK ha hp hq).continuousOn,
    fun z _ t _ ↦ (hasDerivAt_expInt_time hK ha hp hq t z).differentiableAt.differentiableWithinAt,
    fun t _ z _ ↦ (hasDerivAt_expInt_space hK ha hp hq t z).differentiableAt.differentiableWithinAt⟩

/-- The time exponent `q ^ 2 / 2 + c q` gives the heat equation with drift `c`. -/
theorem heat_expInt (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hq : Continuous q) (c : ℝ) :
    Heat (expInt μ (fun _ ↦ 1) (fun x ↦ c * q x + q x ^ 2 / 2) q) c 0 univ univ := by
  have ha : Continuous fun _ : ℝ ↦ (1 : ℂ) := continuous_const
  have hp : Continuous fun x ↦ c * q x + q x ^ 2 / 2 := by fun_prop
  refine ⟨joint_expInt hK ha hp hq, fun t _ z _ ↦ ?_⟩
  have h1 : deriv (expInt μ (fun _ ↦ 1) (fun x ↦ c * q x + q x ^ 2 / 2) q t) =
      expInt μ (fun x ↦ 1 * q x) (fun x ↦ c * q x + q x ^ 2 / 2) q t :=
    funext fun z ↦ (hasDerivAt_expInt_space hK ha hp hq t z).deriv
  have ha1 : Continuous fun x : ℝ ↦ (1 : ℂ) * q x := by fun_prop
  have ha2 : Continuous fun x : ℝ ↦ (1 : ℂ) * q x * q x := by fun_prop
  rw [(hasDerivAt_expInt_time hK ha hp hq t z).deriv, h1,
    (hasDerivAt_expInt_space hK ha1 hp hq t z).deriv, zero_mul, add_zero]
  unfold expInt
  rw [div_eq_inv_mul, const_mul_integral, const_mul_integral,
    ← integral_add ((integrable_term hK ha2 hp hq t z).const_mul _)
      ((integrable_term hK ha1 hp hq t z).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  push_cast
  ring

/-- One factor at complex times. -/
def cfactor (μ : Measure ℝ) (σ k m : ℝ) (t u : ℂ) : ℂ :=
  expInt μ (fun _ ↦ 1) (fun x ↦ σ * k * (x - m) + (x - m) ^ 2 / 2) (fun x ↦ x - m) t u

theorem cfactor_ofReal (μ : Measure ℝ) (σ k m t : ℝ) (u : ℂ) :
    cfactor μ σ k m t u = factor μ σ k m t u := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [one_mul]
  congr 1
  push_cast
  ring

theorem heat_cfactor (hK : ∀ᵐ x ∂μ, |x| ≤ K) (σ k m : ℝ) :
    Heat (cfactor μ σ k m) ((σ * k : ℝ) : ℂ) 0 univ univ :=
  heat_expInt hK (q := fun x ↦ x - m) (by fun_prop) (σ * k)

/-- The transform at complex times. -/
def cheat (μ : Measure ℝ) (t z : ℂ) : ℂ :=
  expInt μ (fun _ ↦ 1) (fun x ↦ 0 * x + x ^ 2 / 2) (fun x ↦ x) t z

theorem cheat_ofReal (μ : Measure ℝ) (t : ℝ) (z : ℂ) : cheat μ t z = heat μ t z := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [one_mul]
  congr 1
  push_cast
  ring

theorem heat_cheat (hK : ∀ᵐ x ∂μ, |x| ≤ K) : Heat (cheat μ) 0 0 univ univ := by
  have := heat_expInt hK (q := fun x ↦ x) continuous_id 0
  rwa [Complex.ofReal_zero] at this

end MMSE.Bounded.Tilt
