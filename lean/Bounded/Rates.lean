import Bounded.Late
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Growth of the weights, and comparison of the two sides of an equation at late times. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ENNReal

namespace MMSE.Bounded.Tilt

/-- An integrable function is small compared with `1 / T` at arbitrarily late times. -/
theorem exists_times {v : ℝ → ℝ} {T₀ : ℝ} (hv : IntegrableOn v (Ici T₀)) (h0 : ∀ T, 0 ≤ v T) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ Tendsto (fun n ↦ x n * v (x n)) atTop (𝓝 0) := by
  have key (ε : ℝ) (hε : 0 < ε) (N : ℝ) : ∃ T, N ≤ T ∧ 0 ≤ T ∧ T * v T < ε := by
    by_contra! hcon
    set R := max (max N T₀) 1 with hR
    have hR1 : 1 ≤ R := le_max_right _ _
    refine not_integrableOn_Ici_inv (a := R) ?_
    have h1 : IntegrableOn (fun T ↦ ε⁻¹ * v T) (Ici R) :=
      (hv.mono_set (Ici_subset_Ici.mpr ((le_max_right _ _).trans (le_max_left _ _)))).const_mul _
    refine Integrable.mono' h1 (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with T hT
    have hT' : R ≤ T := hT
    have hT0 : 0 < T := by linarith
    have h2 := hcon T (((le_max_left _ _).trans (le_max_left _ _)).trans hT') hT0.le
    rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div, div_le_iff₀ hT0,
      show ε⁻¹ * v T * T = (T * v T) / ε by field_simp]
    exact (one_le_div hε).mpr h2
  choose x hx1 hx0 hx2 using fun n : ℕ ↦ key (1 / (n + 1)) (by positivity) n
  refine ⟨x, tendsto_atTop_mono hx1 tendsto_natCast_atTop_atTop, ?_⟩
  exact squeeze_zero (fun n ↦ mul_nonneg (hx0 n) (h0 _)) (fun n ↦ (hx2 n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K b : ℝ} {a a' : ℝ → ℝ}

theorem Balance.norm_phase {p n : Measure ℝ} (a : ℝ → ℝ) (j : ℤ) (T : ℝ) :
    ‖Balance.phase p n a j T‖ = exp (-(height j ^ 2 / (2 * T * Balance.halfGap p n a T ^ 2))) := by
  rw [Balance.phase, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I,
    one_mul, mul_one, Complex.norm_exp, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re,
    Complex.ofReal_re, mul_zero, zero_sub]

/-- The first correction to the modulus of the phase. -/
theorem Balance.tendsto_norm_phase {p n : Measure ℝ} (h : Balance p n K b a a') (j : ℤ) :
    Tendsto (fun T ↦ T * (‖Balance.phase p n a j T‖ - 1)) atTop
      (𝓝 (-(height j ^ 2 / (2 * K ^ 2)))) := by
  have hK := h.pos
  set s : ℝ → ℝ := fun T ↦ height j ^ 2 / (2 * T * Balance.halfGap p n a T ^ 2) with hs
  have h1 : Tendsto (fun T ↦ T * s T) atTop (𝓝 (height j ^ 2 / (2 * K ^ 2))) := by
    have h2 : Tendsto (fun T ↦ height j ^ 2 / (2 * Balance.halfGap p n a T ^ 2)) atTop
        (𝓝 (height j ^ 2 / (2 * K ^ 2))) :=
      tendsto_const_nhds.div ((h.tendsto_halfGap.pow 2).const_mul 2) (by positivity)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0, h.tendsto_halfGap.eventually (lt_mem_nhds hK)] with T h3 h4
    simp only [hs]
    field_simp
  have h2 : Tendsto s atTop (𝓝 0) := by
    have h3 := h1.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T h4
    field_simp
  -- the difference quotient of the exponential
  have h3 : Tendsto (fun T ↦ dslope exp 0 (-s T)) atTop (𝓝 1) := by
    have h4 : ContinuousAt (dslope exp 0) 0 :=
      continuousAt_dslope_same.mpr Real.differentiableAt_exp
    have h5 := h4.tendsto.comp (show Tendsto (fun T ↦ -s T) atTop (𝓝 0) by simpa using h2.neg)
    rwa [dslope_same, Real.deriv_exp, Real.exp_zero] at h5
  have h4 := (h1.neg).mul h3
  rw [mul_one] at h4
  refine h4.congr fun T ↦ ?_
  have h5 := sub_smul_dslope exp 0 (-s T)
  rw [sub_zero, smul_eq_mul, Real.exp_zero] at h5
  rw [Balance.norm_phase]
  change _ = T * (exp (-s T) - 1)
  rw [← h5]
  ring

theorem Balance.bigB_pos [NeZero (posHalf ρ)] (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    {T : ℝ} (hk : 0 < Balance.halfGap (posHalf ρ) (negHalf ρ) a T) :
    0 < Balance.bigB (posHalf ρ) (negHalf ρ) a T := by
  have := mom_zero_pos h.abs_right a T
  unfold Balance.bigB
  positivity

/-- The size of the weights grows like `exp (K ^ 2 T / 2)` up to subexponential factors. -/
theorem Ends.tendsto_log_bigB (hρ : Ends ρ K) (h : Balance (posHalf ρ) (negHalf ρ) K b a a') :
    Tendsto (fun T ↦ log (Balance.bigB (posHalf ρ) (negHalf ρ) a T) / T) atTop (𝓝 (K ^ 2 / 2)) := by
  have := hρ.halves.neZero_right
  have := hρ.halves.neZero_left
  have hK := h.pos
  set p := posHalf ρ with hp
  set n := negHalf ρ
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsh := h.tendsto_shift_div
  -- the mass of the half
  have hmom : Tendsto (fun T ↦ log (mom p a 0 T) / T) atTop (𝓝 (K ^ 2 / 2)) := by
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · obtain ⟨c, hc0, hcK, hcl⟩ : ∃ c, 0 ≤ c ∧ c < K ∧ l < c ^ 2 / 2 := by
        have h1 : Tendsto (fun c : ℝ ↦ c ^ 2 / 2) (𝓝[<] K) (𝓝 (K ^ 2 / 2)) :=
          ((continuous_id.pow 2).div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        obtain ⟨c, h2, h3⟩ := ((h1.eventually (lt_mem_nhds hl)).and
          (Ioo_mem_nhdsLT hK)).exists
        exact ⟨c, h3.1.le, h3.2, h2⟩
      have hm : 0 < p.real (Ioi c) :=
        ENNReal.toReal_pos (hρ.halves.end_right c hcK).ne' (measure_ne_top _ _)
      have h1 : Tendsto (fun T ↦ c ^ 2 / 2 - K * |a T / T| + log (p.real (Ioi c)) * T⁻¹) atTop
          (𝓝 (c ^ 2 / 2)) := by
        have := (tendsto_const_nhds (x := c ^ 2 / 2)).sub (hsh.abs.const_mul K)
          |>.add (hinv.const_mul (log (p.real (Ioi c))))
        simpa using this
      filter_upwards [h1.eventually (lt_mem_nhds hcl), eventually_gt_atTop 0] with T h2 hT
      refine h2.trans_le ?_
      have h3 : exp (T * (c ^ 2 / 2) - |a T| * K) * p.real (Ioi c) ≤ mom p a 0 T := by
        rw [mom_zero]
        have h4 : exp (T * (c ^ 2 / 2) - |a T| * K) * p.real (Ioi c) =
            ∫ _ in Ioi c, exp (T * (c ^ 2 / 2) - |a T| * K) ∂p := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hint : Integrable (fun x ↦ exp (psi a T x)) p := by
          simpa using integrable_weight h.abs_right a 0 T
        rw [h4]
        refine (setIntegral_mono_ae_restrict (integrable_const _).integrableOn
          hint.integrableOn ?_).trans (setIntegral_le_integral hint
            (Eventually.of_forall fun x ↦ (exp_pos _).le))
        filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae h.abs_right]
          with x hx hxK
        refine exp_le_exp.mpr ?_
        have hx' : c < x := hx
        have h5 : -(|a T| * K) ≤ a T * x := by
          have h6 : |a T * x| ≤ |a T| * K := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxK (abs_nonneg _)
          linarith [neg_abs_le (a T * x)]
        have h6 : T * (c ^ 2 / 2) ≤ T * (x ^ 2 / 2) := by
          have : c ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hc0 hx'.le 2
          gcongr
        rw [psi]
        linarith
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_mul (exp_pos _).ne' hm.ne', Real.log_exp] at h4
      rw [le_div_iff₀ hT, abs_div, abs_of_pos hT]
      refine le_trans (le_of_eq ?_) h4
      field_simp
    · set m := p.real univ with hm
      have hm0 : 0 < m := measureReal_univ_pos
      have h1 : Tendsto (fun T ↦ K ^ 2 / 2 + K * |a T / T| + log m * T⁻¹) atTop
          (𝓝 (K ^ 2 / 2)) := by
        have := (tendsto_const_nhds (x := K ^ 2 / 2)).add (hsh.abs.const_mul K)
          |>.add (hinv.const_mul (log m))
        simpa using this
      filter_upwards [h1.eventually (gt_mem_nhds hl), eventually_gt_atTop 0] with T h2 hT
      refine lt_of_le_of_lt ?_ h2
      have h3 : mom p a 0 T ≤ exp (T * (K ^ 2 / 2) + |a T| * K) * m := by
        rw [mom_zero]
        have h4 : exp (T * (K ^ 2 / 2) + |a T| * K) * m =
            ∫ _, exp (T * (K ^ 2 / 2) + |a T| * K) ∂p := by
          rw [integral_const, smul_eq_mul, mul_comm]
        rw [h4]
        refine integral_mono_ae (by simpa using integrable_weight h.abs_right a 0 T)
          (integrable_const _) (h.abs_right.mono fun x hx ↦ exp_le_exp.mpr ?_)
        have := (le_abs_self _).trans (abs_psi_le (α := a) (t := T) hx le_rfl)
        rwa [abs_of_pos hT] at this
      have h4 := Real.log_le_log (mom_zero_pos h.abs_right a T) h3
      rw [Real.log_mul (exp_pos _).ne' hm0.ne', Real.log_exp] at h4
      rw [div_le_iff₀ hT, abs_div, abs_of_pos hT]
      refine h4.trans (le_of_eq ?_)
      field_simp
  have hk : Tendsto (fun T ↦ log (2 * Balance.halfGap p n a T) * T⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T ↦ log (2 * Balance.halfGap p n a T)) atTop (𝓝 (log (2 * K))) :=
      (h.tendsto_halfGap.const_mul 2).log (by positivity)
    simpa using h1.mul hinv
  have hs2 : Tendsto (fun T ↦ (a T / T) ^ 2 / 2) atTop (𝓝 0) := by
    simpa using (hsh.pow 2).div_const 2
  have h1 := (hmom.add hk).add hs2
  rw [add_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.tendsto_halfGap.eventually (lt_mem_nhds hK)] with T hT hkT
  have hmp := mom_zero_pos h.abs_right a T
  have e : Balance.bigB p n a T = mom p a 0 T * (2 * Balance.halfGap p n a T) *
      exp (a T ^ 2 / (2 * T)) := by rw [Balance.bigB]; ring
  rw [e, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_mul hmp.ne' (by positivity),
    Real.log_exp]
  field_simp

end MMSE.Bounded.Tilt
