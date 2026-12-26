import Bounded.PointLimit
import Bounded.Growth
import Bounded.SizeLate

/-! Every law with end points `K` and `-K` has a balance point, and its conditional variances
are integrable at late times. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

variable {p n : Measure ℝ} {K : ℝ}

/-- The second moment is close to `K ^ 2` when the mean is close to `K`. -/
theorem second_moment [IsFiniteMeasure p] [NeZero p] (hp : ∀ᵐ x ∂p, 0 ≤ x ∧ x ≤ K)
    (a : ℝ → ℝ) (T : ℝ) :
    K ^ 2 - 2 * K * (K - mean p a T) ≤ mom p a 2 T / mom p a 0 T ∧
      mom p a 2 T / mom p a 0 T ≤ K ^ 2 := by
  have hK : ∀ᵐ x ∂p, |x| ≤ K := hp.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩
  have h0 := mom_zero_pos hK a T
  have i0 := integrable_weight hK a 0 T
  have i1 := integrable_weight hK a 1 T
  have i2 := integrable_weight hK a 2 T
  constructor
  · rw [le_div_iff₀ h0, mean]
    have e1 : (K ^ 2 - 2 * K * (K - mom p a 1 T / mom p a 0 T)) * mom p a 0 T =
        2 * K * mom p a 1 T - K ^ 2 * mom p a 0 T := by field_simp; ring
    rw [e1, mom, mom, mom, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i0.const_mul _)]
    refine integral_mono_ae ((i1.const_mul _).sub (i0.const_mul _)) i2 (Eventually.of_forall
      fun x ↦ ?_)
    have : 0 ≤ (x - K) ^ 2 * exp (psi a T x) := by positivity
    simp only [pow_one, pow_zero, one_mul]
    linarith
  · rw [div_le_iff₀ h0, mom, mom, ← integral_const_mul]
    refine integral_mono_ae i2 (i0.const_mul _) (hp.mono fun x hx ↦ ?_)
    simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (exp_pos _).le

namespace Halves

variable [IsFiniteMeasure p] [IsFiniteMeasure n]

omit [IsFiniteMeasure p] [IsFiniteMeasure n] in
theorem neZero_right (h : Halves p n K) : NeZero p :=
  ⟨fun h0 ↦ by have := h.end_right 0 h.pos; simp [h0] at this⟩

omit [IsFiniteMeasure p] [IsFiniteMeasure n] in
theorem neZero_left (h : Halves p n K) : NeZero n :=
  ⟨fun h0 ↦ by have := h.end_left 0 h.pos; simp [h0] at this⟩

omit [IsFiniteMeasure n] in
/-- The mean of the right half tends to the end point. -/
theorem tendsto_mean (h : Halves p n K) {a : ℝ → ℝ}
    (ha : ∀ ε > 0, ∀ᶠ T in atTop, |a T| ≤ ε * T) : Tendsto (mean p a) atTop (𝓝 K) := by
  have hK := h.pos
  have := h.neZero_right
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧ δ ≤ K / 2 :=
    ⟨min (ε / 2) (K / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hP := h.real_right_pos (c := K - δ / 2) (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = K * p.real univ / p.real (Ioi (K - δ / 2)) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  -- the gain in the exponent
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = δ * K / 16 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hlim : Tendsto (fun T : ℝ ↦ exp (γ * T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ0)
  filter_upwards [ha (δ / 16) (by positivity), hlim.eventually_gt_atTop (2 * Q / ε),
    eventually_ge_atTop 0] with T hT1 hT2 hT0
  have h0 := mom_zero_pos h.abs_right a T
  have hm := (abs_le.mp (abs_mean_le h.abs_right a T)).2
  have i0 := integrable_weight h.abs_right a 0 T
  have i1 := integrable_weight h.abs_right a 1 T
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]
  -- lower bound for the mass
  set E := T * ((K - δ / 2) ^ 2 / 2) - δ / 16 * T * K with hE
  have low : p.real (Ioi (K - δ / 2)) * exp E ≤ mom p a 0 T :=
    h.le_tmom (T := T) (y := a T) fun x hx h0 hxK ↦ by
      have e1 : (K - δ / 2) ^ 2 / 2 ≤ x ^ 2 / 2 := by
        have : (K - δ / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hx.le 2
        linarith
      have e2 : -(δ / 16 * T * K) ≤ a T * x := by
        have e3 : |a T * x| ≤ δ / 16 * T * K := by
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_mul hT1 hxK h0 (by positivity)
        exact (abs_le.mp e3).1
      linarith [mul_le_mul_of_nonneg_left e1 hT0]
  -- the part away from the end point
  have key : ∫ x, (K - x) * exp (psi a T x) ∂p ≤
      δ * mom p a 0 T + K * p.real univ * exp (E - γ * T) := by
    have e0 : δ * mom p a 0 T + K * p.real univ * exp (E - γ * T) =
        ∫ x, (δ * (x ^ 0 * exp (psi a T x)) + K * exp (E - γ * T)) ∂p := by
      rw [integral_add (i0.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, mom]
      ring
    rw [e0]
    refine integral_mono_ae (integrable_cont h.abs_right (by
      have := continuous_psi a T; fun_prop)) ((i0.const_mul _).add (integrable_const _)) ?_
    filter_upwards [h.right] with x hx
    rw [pow_zero, one_mul]
    by_cases hc : K - δ ≤ x
    · have e1 := mul_le_mul_of_nonneg_right (show K - x ≤ δ by linarith) (exp_pos (psi a T x)).le
      have e2 : 0 ≤ K * exp (E - γ * T) := by positivity
      linarith
    · have hc' := not_le.mp hc
      have e1 : psi a T x ≤ E - γ * T := by
        have e2 : a T * x ≤ δ / 16 * T * K := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg hx.1]
          exact mul_le_mul hT1 hx.2 hx.1 (by positivity)
        have e3 : x ^ 2 / 2 ≤ (K - δ / 2) ^ 2 / 2 - 3 * (δ * K / 16) := by
          have : x ^ 2 ≤ (K - δ) ^ 2 := pow_le_pow_left₀ hx.1 hc'.le 2
          nlinarith
        have e4 := mul_le_mul_of_nonneg_left e3 hT0
        rw [psi, hE, hγ]
        linarith
      have e5 : (K - x) * exp (psi a T x) ≤ K * exp (E - γ * T) :=
        mul_le_mul (by linarith [hx.1]) (exp_le_exp.mpr e1) (exp_pos _).le hK.le
      have e6 : 0 ≤ δ * exp (psi a T x) := by positivity
      linarith
  have e1 : (K - mean p a T) * mom p a 0 T = ∫ x, (K - x) * exp (psi a T x) ∂p := by
    have e2 : ∀ x, (K - x) * exp (psi a T x) =
        K * (x ^ 0 * exp (psi a T x)) - x ^ 1 * exp (psi a T x) := fun x ↦ by ring
    simp only [e2]
    rw [integral_sub (i0.const_mul _) i1, integral_const_mul, mean]
    change _ = K * mom p a 0 T - mom p a 1 T
    field_simp
  have e2 : K * p.real univ * exp (E - γ * T) < ε / 2 * mom p a 0 T := by
    rw [div_lt_iff₀ hε] at hT2
    have e3 : K * p.real univ = Q * p.real (Ioi (K - δ / 2)) := by
      rw [hQ, div_mul_cancel₀ _ hP.ne']
    have e4 : exp E = exp (γ * T) * exp (E - γ * T) := by rw [← exp_add]; congr 1; ring
    rw [e4] at low
    have e5 := mul_lt_mul_of_pos_right hT2 (mul_pos hP (exp_pos (E - γ * T)))
    rw [e3]
    nlinarith
  have e3 : δ * mom p a 0 T ≤ ε / 2 * mom p a 0 T := mul_le_mul_of_nonneg_right hδ1 h0.le
  refine lt_of_mul_lt_mul_right ?_ h0.le
  rw [e1]
  linarith

/-- Every law with the end points `K` and `-K` has a balance point. -/
theorem exists_balance (h : Halves p n K) (b : ℝ) :
    ∃ a a' : ℝ → ℝ, Balance p n K b a a' ∧ (∀ T, mom n a 0 T = mom p a 0 T) := by
  have hK := h.pos
  have := h.neZero_right
  have := h.neZero_left
  have := neZero_neg n
  obtain ⟨a, ha⟩ := h.exists_point
  have hs (ε : ℝ) (hε : ε > 0) := h.point_small ha hε
  have hd (T : ℝ) := hasDerivAt_of_excess h.abs_right h.abs_left ha (h.slope_pos (T, a T))
  have hca : Continuous a := continuous_iff_continuousAt.mpr fun T ↦ (hd T).continuousAt
  have heq (T : ℝ) : mom n a 0 T = mom p a 0 T := by
    have := (ha T (a T)).mpr rfl
    rw [excess, tmom_eq, tmom_eq] at this
    linarith
  have hp := h.tendsto_mean hs
  have hn : Tendsto (mean n a) atTop (𝓝 (-K)) := by
    have h1 := (h.reflect.tendsto_mean (a := fun T ↦ -a T) (fun ε hε ↦
      (hs ε hε).mono fun T hT ↦ by rwa [abs_neg])).neg
    exact h1.congr fun T ↦ by rw [mean_reflect, neg_neg]
  refine ⟨a, _, ⟨hK, h.right, h.left, fun T _ ↦ hd T, ?_, fun T _ ↦ heq T, ?_, hp, hn⟩, heq⟩
  · have hc : Continuous fun T : ℝ ↦ (T, a T) := by fun_prop
    have c1 := (continuous_tmom h.abs_right 1).comp hc
    have c2 := (continuous_tmom h.abs_right 2).comp hc
    have c3 := (continuous_tmom h.abs_left 1).comp hc
    have c4 := (continuous_tmom h.abs_left 2).comp hc
    exact (((c2.sub c4).div_const 2).neg.div (c1.sub c3)
      fun T ↦ (h.slope_pos (T, a T)).ne').continuousOn
  · -- the velocity in terms of the conditional moments
    have q1 : Tendsto (fun T ↦ mom p a 2 T / mom p a 0 T) atTop (𝓝 (K ^ 2)) := by
      have l1 : Tendsto (fun T ↦ K ^ 2 - 2 * K * (K - mean p a T)) atTop (𝓝 (K ^ 2)) := by
        have := ((hp.const_sub K).const_mul (2 * K)).const_sub (K ^ 2)
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le l1 tendsto_const_nhds
        (fun T ↦ (second_moment h.right a T).1) fun T ↦ (second_moment h.right a T).2
    have q2 : Tendsto (fun T ↦ mom n a 2 T / mom n a 0 T) atTop (𝓝 (K ^ 2)) := by
      have e (T : ℝ) := second_moment h.reflect.right (fun T ↦ -a T) T
      have m2 (T : ℝ) : mom (n.map Neg.neg) (fun T ↦ -a T) 2 T = mom n a 2 T := by
        rw [mom_reflect]; ring
      have m0 (T : ℝ) : mom (n.map Neg.neg) (fun T ↦ -a T) 0 T = mom n a 0 T := by
        rw [mom_reflect]; ring
      simp only [m0, m2, mean_reflect, sub_neg_eq_add] at e
      have l1 : Tendsto (fun T ↦ K ^ 2 - 2 * K * (K + mean n a T)) atTop (𝓝 (K ^ 2)) := by
        have := ((hn.const_add K).const_mul (2 * K)).const_sub (K ^ 2)
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le l1 tendsto_const_nhds
        (fun T ↦ (e T).1) fun T ↦ (e T).2
    have q3 := (((q1.sub q2).div_const 2).neg).div (hp.sub hn) (by linarith)
    have e0 : -((K ^ 2 - K ^ 2) / 2) / (K - -K) = 0 := by rw [sub_self]; simp
    rw [e0] at q3
    refine q3.congr fun T ↦ ?_
    have m0 := (mom_zero_pos h.abs_right a T).ne'
    have s0 := (h.slope_pos (T, a T)).ne'
    simp only [tmom_eq] at s0 ⊢
    simp only [Pi.div_apply, mean, heq]
    have e1 : mom p a 1 T / mom p a 0 T - mom n a 1 T / mom p a 0 T =
        (mom p a 1 T - mom n a 1 T) / mom p a 0 T := by ring
    have e2 : -((mom p a 2 T / mom p a 0 T - mom n a 2 T / mom p a 0 T) / 2) =
        -((mom p a 2 T - mom n a 2 T) / 2) / mom p a 0 T := by ring
    rw [e1, e2, div_div_div_cancel_right₀ m0]

end Halves

namespace Balance

variable [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n] {b : ℝ} {a a' : ℝ → ℝ}

/-- The conditional variances are integrable at late times. -/
theorem integrable_spread (h : Balance p n K b a a') :
    ∃ T₂, b < T₂ ∧ IntegrableOn (spread p n a) (Ici T₂) := by
  have hK := h.pos
  have := neZero_neg n
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  refine ⟨T₁ + 1, by linarith, ?_⟩
  have h1 := integrableOn_var (μ := p) (c := K / 8) (r := T₁) h.right h.shift h.cont hT₁
    (by positivity) fun t ht ↦ by
      obtain ⟨l1, l2, -⟩ := hl t ht
      linarith [(abs_le.mp l1).1, (abs_le.mp l2).1]
  have h2 := integrableOn_var (μ := n.map Neg.neg) (c := K / 8) (r := T₁) h.reflect.right
    h.reflect.shift h.reflect.cont hT₁ (by positivity) fun t ht ↦ by
      obtain ⟨l1, -, l3⟩ := hl t ht
      rw [mean_reflect]
      linarith [(abs_le.mp l1).2, (abs_le.mp l3).2]
  have e : spread p n a = fun t ↦ var p a t + var (n.map Neg.neg) (fun T ↦ -a T) t :=
    funext fun t ↦ by rw [spread, var_reflect]
  rw [e]
  have h3 : IntegrableOn (fun t ↦ var p a t + var (n.map Neg.neg) (fun T ↦ -a T) t) (Ioi T₁) :=
    Integrable.add h1 h2
  exact h3.mono_set fun t ht ↦ lt_of_lt_of_le (by linarith) (mem_Ici.mp ht)

end Balance

end MMSE.Bounded.Tilt
