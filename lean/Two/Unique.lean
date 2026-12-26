import Two.Track
import Contour.Translate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! If the transform of the difference vanishes on a set with an accumulation point at one time, then
the two laws are equal. Continuity of the coefficients of the flow. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K T : ℝ}

/-- A bounded law is determined by its transform at one time. -/
theorem eq_of_heat (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K)
    (h : ∀ z, heat P T z = heat R T z) : P = R := by
  let φ : ℝ → ENNReal := fun x ↦ ENNReal.ofReal (Real.exp (T * (x ^ 2 / 2)))
  have hφ : Measurable φ := by fun_prop
  have fin {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : ∀ᵐ x ∂Q, |x| ≤ K) :
      IsFiniteMeasure (Q.withDensity φ) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (f := fun x : ℝ ↦ Real.exp (T * (x ^ 2 / 2))) (by fun_prop)
    refine isFiniteMeasure_withDensity_ofReal (Integrable.of_bound (C := M) (by fun_prop) ?_).2
    filter_upwards [hQ] with x hx using hM x (abs_le.mp hx)
  have char {Q : Measure ℝ} [IsProbabilityMeasure Q] (t : ℝ) :
      charFun (Q.withDensity φ) t = heat Q T (t * Complex.I) := by
    rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hφ
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top), heat]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    refine (Complex.real_smul (x := Real.exp (T * (x ^ 2 / 2)))).trans ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    ring
  have back {Q : Measure ℝ} [IsProbabilityMeasure Q] :
      (Q.withDensity φ).withDensity (fun x ↦ (φ x)⁻¹) = Q :=
    withDensity_inv_same hφ (Eventually.of_forall fun x ↦ by
      simp only [φ, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _)
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_ne_top)
  have := fin hP
  have := fin hR
  have e : P.withDensity φ = R.withDensity φ :=
    Measure.ext_of_charFun (funext fun t ↦ by rw [char, char, h])
  rw [← back (Q := P), e, back]

/-- **Uniqueness.** -/
theorem eq_of_tr (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) (hT : 0 < T) {c : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] c, tr volume (tails P R) T z = 0) : P = R := by
  have sub (z : ℂ) := peak_sub hK hP hR hT z
  have dP (z : ℂ) := peak_deriv (Symm.compact_of_bound hP) hT z
  have dR (z : ℂ) := peak_deriv (Symm.compact_of_bound hR) hT z
  have hd : Differentiable ℂ fun z ↦ Symm.peak P T z - Symm.peak R T z := fun z ↦
    ((dP z).sub (dR z)).differentiableAt
  have h1 : (fun z ↦ Symm.peak P T z - Symm.peak R T z) = fun _ ↦ 0 := by
    refine (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
      (analyticOnNhd_const) (z₀ := c) (h.mono fun z hz ↦ ?_)
    rw [sub z, hz, mul_zero]
  refine eq_of_heat hP hR (T := T) fun z ↦ ?_
  have h2 := ((dP z).sub (dR z)).unique (by
    have := hasDerivAt_const z (0 : ℂ)
    rwa [← h1] at this)
  have hs0 : ((√T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  rw [← mul_sub, ← mul_sub] at h2
  exact sub_eq_zero.mp (((mul_eq_zero.mp h2).resolve_left (div_ne_zero Complex.I_ne_zero hs0)
    |> mul_eq_zero.mp).resolve_left (Complex.exp_ne_zero _))

theorem norm_gauge (b c e : ℝ → ℝ) (T x : ℝ) :
    ‖Complex.exp (-gauge b c e T x)‖ = Real.exp (-(b T * c T * x ^ 2 / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have : -gauge b c e T x = ((-(b T * c T * x ^ 2 / 2) : ℝ) : ℂ) + ((b T * e T * x : ℝ) : ℂ) * Complex.I := by
    rw [gauge]; push_cast; ring
  rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- The energy on a segment is positive for different laws. -/
theorem size_pos (hK : 0 ≤ K) (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) (hne : P ≠ R)
    (hT : 0 < T) {A b c e : ℝ → ℝ} (hb : b T ≠ 0)
    (hc : Continuous (seg volume (tails P R) A b c e T)) :
    0 < size (seg volume (tails P R) A b c e) T := by
  have h0 : 0 ≤ size (seg volume (tails P R) A b c e) T :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
  refine h0.lt_of_ne fun h1 ↦ hne ?_
  have h2 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae (a := -1) (b := 1) (μ := volume)
    (f := fun x ↦ ‖seg volume (tails P R) A b c e T x‖ ^ 2)
    (Eventually.of_forall fun x ↦ sq_nonneg _) ((hc.norm.pow 2).intervalIntegrable _ _)).mp h1.symm
  rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < -1), union_empty] at h2
  have h3 : ∀ᵐ x ∂volume.restrict (Ioc (-1 : ℝ) 1), tr volume (tails P R) T (point A b T x) = 0 := by
    filter_upwards [h2] with x hx
    have h4 : seg volume (tails P R) A b c e T x = 0 := by
      simpa using hx
    exact (mul_eq_zero.mp h4).resolve_left (Complex.exp_ne_zero _)
  refine eq_of_tr hK hP hR hT (c := A T) ?_
  have h5 : ∃ᶠ x : ℝ in 𝓝[≠] 0, tr volume (tails P R) T (point A b T x) = 0 := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.mp hU
    by_contra! hcon
    have h6 : volume (Ioo 0 (min δ 1)) = 0 := by
      have h7 := (ae_restrict_iff' measurableSet_Ioc).mp h3
      refine measure_mono_null (fun x hx ↦ ?_) h7
      have h8 := lt_min_iff.mp hx.2
      simp only [mem_compl_iff, mem_setOf_eq, not_forall]
      refine ⟨⟨by linarith [hx.1], h8.2.le⟩, hcon x (hs ⟨?_, hx.1.ne'⟩)⟩
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le]
      exact h8.1
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h6
    have : 0 < min δ 1 := by positivity
    linarith
  have h9 : Tendsto (fun x : ℝ ↦ point A b T x) (𝓝[≠] 0) (𝓝[≠] (A T : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun x : ℝ ↦ point A b T x) 0 := by unfold point; fun_prop
      have h := this.tendsto
      simp only [point, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx h10
      have : (b T : ℂ) * x * Complex.I = 0 := by
        have h11 : point A b T x = A T := h10
        rw [point] at h11
        linear_combination h11
      rcases mul_eq_zero.mp this with h12 | h12
      · rcases mul_eq_zero.mp h12 with h13 | h13
        · exact hb (by exact_mod_cast h13)
        · exact hx (by exact_mod_cast h13)
      · exact Complex.I_ne_zero h12
  exact h9.frequently h5

/-- Rates of size `g` have bounded primitives. -/
theorem Summed.bound {g f f' : ℝ → ℝ} {C T₀ : ℝ} (hg : Summed g T₀)
    (hf : ∀ T, T₀ < T → HasDerivAt f (f' T) T ∧ |f' T| ≤ C * g T) :
    ∃ M, ∀ T, T₀ + 1 ≤ T → |f T| ≤ M := by
  obtain ⟨E, B, hE⟩ := hg.const_mul C
  have mono {s : ℝ} (hs : |s| ≤ 1) : MonotoneOn (fun T ↦ E T + s * f T) (Ioi T₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi T₀) (f' := fun T ↦ C * g T + s * f' T)
      (fun T hT ↦ ((hE T hT).1.add ((hf T hT).1.const_mul s)).continuousAt.continuousWithinAt) ?_ ?_
    · intro T hT
      rw [interior_Ioi] at hT
      exact ((hE T hT).1.add ((hf T hT).1.const_mul s)).hasDerivWithinAt
    · intro T hT
      rw [interior_Ioi] at hT
      have h1 := (hf T hT).2
      have h2 : |s * f' T| ≤ C * g T := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h1
      linarith [(abs_le.mp h2).1]
  have hc : T₀ < T₀ + 1 := lt_add_one T₀
  refine ⟨|f (T₀ + 1)| + 2 * B, fun T hT ↦ ?_⟩
  have hT0 : T₀ < T := hc.trans_le hT
  have a1 := mono (s := 1) (by simp) hc hT0 hT
  have a2 := mono (s := -1) (by simp) hc hT0 hT
  beta_reduce at a1 a2
  have b1 := abs_le.mp (hE T hT0).2
  have b2 := abs_le.mp (hE _ hc).2
  have b3 := abs_le.mp (le_refl |f (T₀ + 1)|)
  rw [abs_le]
  constructor <;> linarith

variable {a g : ℝ → ℝ} {l : ℕ} {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The coefficients of the flow are continuous. -/
theorem Track.cont (h : Track P a l z z' z'' w w' g C T₀) {T₁ : ℝ} (hT₁ : T₀ < T₁)
    (hg : ∀ T, T₁ ≤ T → 0 < half z w T) : ContinuousOn (heatK z w) (Ioi T₁) ∧
      ContinuousOn (rate₀ z z' w) (Ioi T₁) ∧ ContinuousOn (lag₁ z z' w w') (Ioi T₁) ∧
      ContinuousOn (lag₂ z z' w w') (Ioi T₁) ∧ ContinuousOn (pot₀ z z' z'' w w') (Ioi T₁) := by
  have sub : Ioi T₁ ⊆ Ioi T₀ := Ioi_subset_Ioi hT₁.le
  have cre {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi T₀)) : ContinuousOn (fun T ↦ (f T).re) (Ioi T₁) :=
    Complex.continuous_re.comp_continuousOn (hf.mono sub)
  have cim {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi T₀)) : ContinuousOn (fun T ↦ (f T).im) (Ioi T₁) :=
    Complex.continuous_im.comp_continuousOn (hf.mono sub)
  have cz : ContinuousOn (fun T ↦ z T + w T) (Ioi T₀) := fun T hT ↦
    ((h.dz T hT).add (h.dw T hT)).continuousAt.continuousWithinAt
  have cb : ContinuousOn (half z w) (Ioi T₁) := cim cz
  have cb0 : ∀ T ∈ Ioi T₁, half z w T ≠ 0 := fun T hT ↦ (hg T (le_of_lt hT)).ne'
  have cb' : ContinuousOn (half' z' w') (Ioi T₁) := cim (h.cz'.add h.cw')
  have ca' : ContinuousOn (mid' z' w') (Ioi T₁) := cre (h.cz'.add h.cw')
  have cc : ContinuousOn (imPart z') (Ioi T₁) := cim h.cz'
  have ce : ContinuousOn (rePart z') (Ioi T₁) := cre h.cz'
  have cc' : ContinuousOn (imPart z'') (Ioi T₁) := cim h.cz''
  have ce' : ContinuousOn (rePart z'') (Ioi T₁) := cre h.cz''
  have c1 : ContinuousOn (heatK z w) (Ioi T₁) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (cb.pow 2)) fun T hT ↦ ?_
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (cb0 T hT))
  have c3 : ContinuousOn (lag₁ z z' w w') (Ioi T₁) := (cb'.sub cc).div cb cb0
  have c4 : ContinuousOn (lag₂ z z' w w') (Ioi T₁) := (ca'.sub ce).div cb cb0
  refine ⟨c1, ?_, c3, c4, ?_⟩
  · exact (((ce.pow 2).neg).div_const 2).sub (c1.mul (cb.mul cc))
  · exact (cb.mul (cc'.abs.add ce'.abs)).add
      (((continuousOn_const.mul cb).mul (c3.abs.add c4.abs)).mul (cc.abs.add ce.abs))

end MMSE.Two
