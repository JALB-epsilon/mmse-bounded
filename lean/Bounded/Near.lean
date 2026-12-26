import Bounded.SizeBoth

/-! The factors at complex times are close to one when the integral of the variances is small. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} {K : ℝ} [IsProbabilityMeasure μ]

/-- Distance of a factor from one, at complex times. -/
theorem norm_cfactor_sub_one (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K) {k m κ h w Y : ℝ} {t u : ℂ}
    (hκ : 0 < κ) (hκ' : κ ≤ k - m / 2) (h1 : ∫ x, (x - m) ∂μ = 0)
    (h2 : ∫ x, (x - m) ^ 2 ∂μ = w)
    (hp : ∫ x, exp (h * (k * (x - m) + (x - m) ^ 2 / 2)) ∂μ ≤ exp Y)
    (hn : ∫ x, exp (-h * (k * (x - m) + (x - m) ^ 2 / 2)) ∂μ ≤ exp Y)
    (hu : ‖u‖ + κ * ‖t‖ ≤ κ * h) :
    ‖cfactor μ 1 k m t u - 1‖ ≤ ‖t‖ * w / 2 + 2 * (exp Y - 1) := by
  have hK : ∀ᵐ x ∂μ, |x| ≤ K := hμ.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  let V : ℝ → ℝ := fun x ↦ k * (x - m) + (x - m) ^ 2 / 2
  let W : ℝ → ℂ := fun x ↦ u * (x - m : ℝ) + t * (V x : ℝ)
  have hcV : Continuous V := by fun_prop
  have hcW : Continuous W := by fun_prop
  have i1 : Integrable (fun x ↦ x - m) μ := integrable_cont hK (by fun_prop)
  have i2 : Integrable (fun x ↦ (x - m) ^ 2) μ := integrable_cont hK (by fun_prop)
  have iV : Integrable V μ := integrable_cont hK hcV
  have ip : Integrable (fun x ↦ exp (h * V x)) μ := integrable_cont hK (by fun_prop)
  have im : Integrable (fun x ↦ exp (-h * V x)) μ := integrable_cont hK (by fun_prop)
  have hV : ∫ x, V x ∂μ = w / 2 := by
    change ∫ x, (k * (x - m) + (x - m) ^ 2 / 2) ∂μ = _
    rw [integral_add (i1.const_mul k) (i2.div_const 2), integral_const_mul, integral_div, h1, h2]
    ring
  have iu : Integrable (fun x ↦ u * ((x - m : ℝ) : ℂ)) μ := i1.ofReal.const_mul u
  have it : Integrable (fun x ↦ t * ((V x : ℝ) : ℂ)) μ := iV.ofReal.const_mul t
  have iW : Integrable W μ := iu.add it
  have hW : ∫ x, W x ∂μ = t * ((w / 2 : ℝ) : ℂ) := by
    change ∫ x, (u * ((x - m : ℝ) : ℂ) + t * ((V x : ℝ) : ℂ)) ∂μ = _
    have e1 : ∫ x, ((x - m : ℝ) : ℂ) ∂μ = ((∫ x, (x - m) ∂μ : ℝ) : ℂ) :=
      integral_complex_ofReal
    have e2 : ∫ x, ((V x : ℝ) : ℂ) ∂μ = ((∫ x, V x ∂μ : ℝ) : ℂ) := integral_complex_ofReal
    rw [integral_add iu it, ← const_mul_integral, ← const_mul_integral, e1, e2, h1, hV]
    simp
  have hh : 0 ≤ h := by
    have : 0 ≤ κ * h := le_trans (by positivity) hu
    exact nonneg_of_mul_nonneg_right this hκ
  have hdom : ∀ᵐ x ∂μ, ‖Complex.exp (W x) - 1 - W x‖ ≤
      exp (h * V x) + exp (-h * V x) - 2 := by
    filter_upwards [hμ] with x hx
    rw [neg_mul]
    refine norm_exp_sub_le _ ?_
    have e1 : V x = (x - m) * (k + (x - m) / 2) := by simp only [V]; ring
    have e2 : κ ≤ k + (x - m) / 2 := by linarith [hx.1]
    have e3 : κ * |x - m| ≤ |V x| := by
      rw [e1, abs_mul, abs_of_pos (hκ.trans_le e2), mul_comm]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    have e4 : ‖W x‖ ≤ ‖u‖ * |x - m| + ‖t‖ * |V x| := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg hh]
    refine e4.trans ?_
    have e5 : ‖u‖ * (κ * |x - m|) ≤ ‖u‖ * |V x| := mul_le_mul_of_nonneg_left e3 (norm_nonneg u)
    have e6 : (‖u‖ + κ * ‖t‖) * |V x| ≤ κ * h * |V x| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    refine le_of_mul_le_mul_left ?_ hκ
    linarith
  have hw : 0 ≤ w := by rw [← h2]; exact integral_nonneg fun x ↦ sq_nonneg _
  have iE : Integrable (fun x ↦ Complex.exp (W x)) μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (f := fun x ↦ Complex.exp (W x)) (by fun_prop)
    refine Integrable.of_bound (by fun_prop) C ?_
    filter_upwards [hK] with x hx using hC x (abs_le.mp hx)
  have hsplit : cfactor μ 1 k m t u - 1 = (∫ x, (Complex.exp (W x) - 1 - W x) ∂μ) +
      t * ((w / 2 : ℝ) : ℂ) := by
    have e1 : cfactor μ 1 k m t u = ∫ x, Complex.exp (W x) ∂μ := by
      unfold cfactor expInt
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [W, V, one_mul]
      rw [add_comm]
    have i3 : Integrable (fun x ↦ Complex.exp (W x) - 1) μ := iE.sub (integrable_const _)
    rw [integral_sub i3 iW, integral_sub iE (integrable_const _), hW, e1]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hrem : ‖∫ x, (Complex.exp (W x) - 1 - W x) ∂μ‖ ≤ 2 * (exp Y - 1) := by
    have i4 : Integrable (fun x ↦ exp (h * V x) + exp (-h * V x)) μ := ip.add im
    have i5 : Integrable (fun x ↦ exp (h * V x) + exp (-h * V x) - 2) μ :=
      i4.sub (integrable_const 2)
    refine (norm_integral_le_of_norm_le i5 hdom).trans ?_
    have e1 : ∫ x, (exp (h * V x) + exp (-h * V x) - 2) ∂μ =
        ∫ x, exp (h * V x) ∂μ + ∫ x, exp (-h * V x) ∂μ - 2 := by
      rw [integral_sub i4 (integrable_const 2), integral_add ip im]
      simp
    rw [e1]
    linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x - 1 ≤ 2 * x := by
  have h2 := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h2
  exact (le_abs_self _).trans h2

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ} {S q A : ℝ}

/-- The first factor is close to one at complex times. -/
theorem near_right (h : Balance p n K b a a') (hq : 1 ≤ q) (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A ∧ K ≤ mean p a T - mean n a T)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ -mean n a S / 2) {t u : ℂ}
    (hu : ‖u‖ + κ * ‖t‖ ≤ κ * q)
    (hsmall : twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s) ≤ 1) :
    ‖cfactor (lawAt p a S) 1 ((mean p a S - mean n a S) / 2) (mean p a S) t u - 1‖ ≤
      2 * (twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s)) := by
  have hK := h.pos
  have := lawAt_prob h.abs_right a S
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA S ⟨by linarith, by linarith⟩).1
  have htq : ‖t‖ ≤ q := by
    refine le_of_mul_le_mul_left ?_ hκ
    linarith [norm_nonneg u]
  have h0 := (mom_zero_pos h.abs_right a S).ne'
  have m1 : ∫ x, (x - mean p a S) ∂(lawAt p a S) = 0 := by
    have := integral_centered h.abs_right a S 1 0
    rw [integral_lawAt]
    simpa using this
  have m2 : ∫ x, (x - mean p a S) ^ 2 ∂(lawAt p a S) = var p a S := by
    have := integral_centered h.abs_right a S 0 1
    rw [integral_lawAt]
    simpa using this
  have hp := h.exp_moment hq hS hA (t := q) (by rw [abs_of_nonneg (by linarith)])
  have hn := h.exp_moment hq hS hA (t := -q) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have hv : var p a S ≤ exp (2 * K * (K + A) + K ^ 2) *
      ∫ s in (S - q - 1)..(S + q), spread p n a s := by
    refine (var_le_integral (b := b) h.abs_right h.shift h.cont (by linarith) fun T hT ↦
      (hA T ⟨by linarith [hT.1], by linarith [hT.2]⟩).1).trans ?_
    exact mul_le_mul_of_nonneg_left (h.integral_part h.continuousOn_var
      (fun t ↦ le_add_of_nonneg_right (var_nonneg h.abs_left a t)) hS (by linarith)
      (by linarith) (by linarith)) (exp_pos _).le
  have hv0 := var_nonneg h.abs_right a S
  set I := ∫ s in (S - q - 1)..(S + q), spread p n a s with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ h.spread_nonneg t
  have hw : ‖t‖ * var p a S ≤ q * (exp (2 * K * (K + A) + K ^ 2) * I) :=
    mul_le_mul htq hv hv0 (by linarith)
  have hE : 0 ≤ exp (2 * K * (K + A) + K ^ 2) * (q * I) := by positivity
  have hF : 0 ≤ (1 + 3 * K * (K + A)) * (q * I) := by positivity
  rw [twoCost] at hsmall ⊢
  have hY := exp_sub_one_le (x := (1 + 3 * K * (K + A) +
    exp (2 * K * (K + A) + K ^ 2) / 2) * (q * I)) (by positivity) (by linarith)
  refine (norm_cfactor_sub_one (lawAt_ae h.right a S) hκ (by linarith) m1 m2 hp hn hu).trans ?_
  linarith

/-- The second factor is close to one at complex times. -/
theorem near_left (h : Balance p n K b a a') (hq : 1 ≤ q) (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A ∧ K ≤ mean p a T - mean n a T)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ mean p a S / 2) {t u : ℂ}
    (hu : ‖u‖ + κ * ‖t‖ ≤ κ * q)
    (hsmall : twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s) ≤ 1) :
    ‖cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) S) 1 ((mean p a S - mean n a S) / 2)
      (mean (n.map Neg.neg) (fun T ↦ -a T) S) t u - 1‖ ≤
      2 * (twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s)) := by
  have := neZero_neg n
  have := neZero_neg p
  have e1 : (mean (n.map Neg.neg) (fun T ↦ -a T) S - mean (p.map Neg.neg) (fun T ↦ -a T) S) / 2 =
      (mean p a S - mean n a S) / 2 := by rw [mean_reflect, mean_reflect]; ring
  have e2 : ∫ s in (S - q - 1)..(S + q),
      spread (n.map Neg.neg) (p.map Neg.neg) (fun T ↦ -a T) s =
      ∫ s in (S - q - 1)..(S + q), spread p n a s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp only [spread, var_reflect]; exact add_comm _ _
  have h1 := h.reflect.near_right hq hS (fun T hT ↦ ⟨by rw [abs_neg]; exact (hA T hT).1, by
    rw [mean_reflect, mean_reflect]; linarith [(hA T hT).2]⟩) hκ (by
    rw [mean_reflect, neg_neg]; exact hκ') hu (by rw [e2]; exact hsmall)
  rw [e1, e2] at h1
  exact h1

end Balance

end MMSE.Bounded.Tilt
