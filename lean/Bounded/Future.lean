import Bounded.Entropy

/-! Bounds for exponential integrals at the starting time in terms of later laws.

The law at a later time `h` serves as the reference. The upper bound uses that the
exponent is dominated by the one at time `h`, and the lower bound is Jensen's
inequality with the relative entropy as the cost. -/

noncomputable section
open MeasureTheory Real Set Filter

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} {K : ℝ} {α : ℝ → ℝ}

theorem integrable_cont [IsFiniteMeasure μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hK] with x hx using hC x (abs_le.mp hx)

theorem continuous_psi (α : ℝ → ℝ) (t : ℝ) : Continuous (psi α t) := by
  unfold psi; fun_prop

theorem mom_zero (μ : Measure ℝ) (α : ℝ → ℝ) (t : ℝ) :
    mom μ α 0 t = ∫ x, exp (psi α t x) ∂μ := by simp [mom]

/-- Mean of a quadratic polynomial centered at the mean of the law. -/
theorem integral_centered [IsFiniteMeasure μ] [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K)
    (α : ℝ → ℝ) (h p q : ℝ) :
    (∫ x, (p * (x - mean μ α h) + q * (x - mean μ α h) ^ 2) * exp (psi α h x) ∂μ) /
      mom μ α 0 h = q * var μ α h := by
  have h0 := (mom_zero_pos hK α h).ne'
  set m := mean μ α h with hm
  let c : ℕ → ℝ := fun j ↦ match j with
    | 0 => -(p * m) + q * m ^ 2
    | 1 => p - 2 * q * m
    | _ => q
  have e : ∫ x, (p * (x - m) + q * (x - m) ^ 2) * exp (psi α h x) ∂μ
      = ∑ j ∈ Finset.range 3, c j * mom μ α j h := by
    rw [← integral_poly hK α h c 3]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
    ring
  have h1 : mom μ α 1 h = m * mom μ α 0 h := by rw [hm, mean, div_mul_cancel₀ _ h0]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, zero_add, var, ← hm]
  rw [h1]
  field_simp
  ring

/-- Mean of the exponent under the law it defines. -/
theorem integral_psi [IsFiniteMeasure μ] [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K)
    (α : ℝ → ℝ) (h : ℝ) :
    (∫ x, psi α h x * exp (psi α h x) ∂μ) / mom μ α 0 h
      = entropy μ α h + log (mom μ α 0 h) := by
  have e : ∫ x, psi α h x * exp (psi α h x) ∂μ
      = h / 2 * mom μ α 2 h + α h * mom μ α 1 h := by
    rw [mom, mom, ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_weight hK α 2 h).const_mul _) ((integrable_weight hK α 1 h).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [psi]
    ring
  rw [e, entropy]
  ring

/-- Jensen's inequality after a change of measure. -/
theorem exp_mean_sub_entropy_le [IsFiniteMeasure μ] [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K)
    (α : ℝ → ℝ) (h : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    exp ((∫ x, g x * exp (psi α h x) ∂μ) / mom μ α 0 h - entropy μ α h)
      ≤ ∫ x, exp (g x) ∂μ := by
  have h0 := mom_zero_pos hK α h
  have cψ := continuous_psi α h
  set Z := mom μ α 0 h with hZ
  set G := (∫ x, g x * exp (psi α h x) ∂μ) / Z with hG
  set c := G - (entropy μ α h + log Z) with hc
  have i1 : Integrable (fun x ↦ g x * exp (psi α h x)) μ := integrable_cont hK (by fun_prop)
  have i2 : Integrable (fun x ↦ psi α h x * exp (psi α h x)) μ := integrable_cont hK (by fun_prop)
  have i3 : Integrable (fun x ↦ exp (psi α h x)) μ := integrable_cont hK (by fun_prop)
  have i4 : Integrable (fun x ↦ g x * exp (psi α h x) - psi α h x * exp (psi α h x)) μ :=
    i1.sub i2
  have e : ∫ x, exp c * ((1 - c) * exp (psi α h x) + (g x * exp (psi α h x)
      - psi α h x * exp (psi α h x))) ∂μ = exp c * Z := by
    rw [integral_const_mul, integral_add (i3.const_mul _) i4, integral_const_mul,
      integral_sub i1 i2, ← mom_zero, ← hZ]
    have e1 : ∫ x, g x * exp (psi α h x) ∂μ = G * Z := (div_mul_cancel₀ _ h0.ne').symm
    have e2 : ∫ x, psi α h x * exp (psi α h x) ∂μ = (entropy μ α h + log Z) * Z := by
      rw [← integral_psi hK α h, div_mul_cancel₀ _ h0.ne']
    rw [e1, e2, hc]
    ring
  calc exp (G - entropy μ α h) = exp c * Z := by
        have hz : exp c * Z = exp (c + log Z) := by rw [exp_add, exp_log h0]
        rw [hz, hc]; congr 1; ring
    _ = _ := e.symm
    _ ≤ ∫ x, exp (g x) ∂μ := by
        refine integral_mono (((i3.const_mul _).add i4).const_mul _)
          (integrable_cont hK (by fun_prop)) fun x ↦ ?_
        dsimp only
        have hx := add_one_le_exp (g x - psi α h x - c)
        calc _ = exp (psi α h x + c) * (g x - psi α h x - c + 1) := by rw [exp_add]; ring
          _ ≤ exp (psi α h x + c) * exp (g x - psi α h x - c) :=
              mul_le_mul_of_nonneg_left hx (exp_pos _).le
          _ = exp (g x) := by rw [← exp_add]; congr 1; ring

variable [IsProbabilityMeasure μ]

theorem entropy_zero (h00 : α 0 = 0) : entropy μ α 0 = 0 := by
  simp [entropy, mom_zero, psi, h00]

theorem entropy_nonneg (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (h : ℝ) :
    0 ≤ entropy μ α h := by
  have := exp_mean_sub_entropy_le hK α h (g := fun _ ↦ 0) continuous_const
  simp only [zero_mul, integral_zero, zero_div, zero_sub, exp_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one, exp_le_one_iff] at this
  linarith

/-- The normalizing constant, compared with the exponent at the mean. -/
theorem mom_zero_le (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (h : ℝ) :
    mom μ α 0 h ≤ exp (psi α h (mean μ α h) + h * var μ α h / 2) := by
  have h0 := mom_zero_pos hK α h
  rw [← log_le_iff_le_exp h0]
  have h1 := entropy_nonneg hK α h
  have h2 : entropy μ α h = psi α h (mean μ α h) + h * var μ α h / 2 - log (mom μ α 0 h) := by
    unfold entropy psi var mean
    field_simp
    ring
  linarith

/-- Upper bound for a complex exponential integral. -/
theorem norm_integral_exp_le (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (h : ℝ) {G : ℝ → ℂ}
    (hG : Continuous G)
    (hdom : ∀ᵐ x ∂μ, (G x).re ≤ max 0 (psi α h x - psi α h (mean μ α h))) :
    ‖∫ x, Complex.exp (G x) ∂μ‖ ≤ 1 + exp (h * var μ α h / 2) := by
  have cψ := continuous_psi α h
  set m := mean μ α h
  have i3 : Integrable (fun x ↦ exp (psi α h x - psi α h m)) μ :=
    integrable_cont hK (by fun_prop)
  calc ‖∫ x, Complex.exp (G x) ∂μ‖ ≤ ∫ x, ‖Complex.exp (G x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (1 + exp (psi α h x - psi α h m)) ∂μ := by
        refine integral_mono_ae (integrable_cont hK (by fun_prop))
          ((integrable_const 1).add i3) ?_
        filter_upwards [hdom] with x hx
        rw [Complex.norm_exp]
        rcases le_total (psi α h x - psi α h m) 0 with h' | h'
        · rw [max_eq_left h'] at hx
          linarith [exp_le_one_iff.mpr hx, exp_pos (psi α h x - psi α h m)]
        · rw [max_eq_right h'] at hx
          linarith [exp_le_exp.mpr hx]
    _ = 1 + exp (-psi α h m) * mom μ α 0 h := by
        rw [integral_add (integrable_const 1) i3, mom_zero, ← integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, sub_eq_add_neg,
          exp_add, mul_comm]
    _ ≤ 1 + exp (-psi α h m) * exp (psi α h m + h * var μ α h / 2) := by
        gcongr; exact mom_zero_le hK α h
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- Lower bound for the real exponential integral of a centered quadratic. -/
theorem le_integral_exp (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (h p : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hv : 0 ≤ var μ α h) :
    exp (-entropy μ α h)
      ≤ ∫ x, exp (p * (x - mean μ α h) + q * (x - mean μ α h) ^ 2) ∂μ := by
  refine le_trans ?_ (exp_mean_sub_entropy_le hK α h
    (g := fun x ↦ p * (x - mean μ α h) + q * (x - mean μ α h) ^ 2) (by fun_prop))
  rw [integral_centered hK]
  exact exp_le_exp.mpr (by linarith [mul_nonneg hq hv])

end MMSE.Bounded.Tilt
