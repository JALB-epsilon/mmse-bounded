import Match.Entire

/-! Finitely many unbalanced zeros. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {U : Finset ℂ} {k n : ℂ → ℕ}

/-- The polynomial in the coordinate at infinity. -/
def farProd (U : Finset ℂ) (k : ℂ → ℕ) (s : ℂ) : ℂ := ∏ u ∈ U, (s-u⁻¹)^(k u)

lemma farProd_differentiable (U : Finset ℂ) (k : ℂ → ℕ) : Differentiable ℂ (farProd U k) := by
  unfold farProd
  fun_prop

lemma farProd_zero (h0 : (0:ℂ) ∉ U) : farProd U k 0 ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ ?_
  rw [zero_sub]
  exact neg_ne_zero.mpr (inv_ne_zero fun h => h0 (h ▸ hu))

lemma rootProd_far (h0 : (0:ℂ) ∉ U) {z : ℂ} (hz : z ≠ 0) :
    rootProd U k z = z^(∑ u ∈ U, k u) * farProd U k z⁻¹ := by
  unfold rootProd farProd
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u hu => ?_
  have hu0 : u ≠ 0 := fun h => h0 (h ▸ hu)
  rw [← mul_pow]
  congr 1
  field_simp

/-- A function near zero equal to its own exponential correction is constant. -/
lemma constant_of_lead {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (hp0 : p 0 ≠ 0)
    (h : ∃ᶠ s in 𝓝[≠] (0:ℂ), p s * Complex.exp (s*(deriv p s/p s)) = 1) :
    ∃ r > 0, ∀ s ∈ ball (0:ℂ) r, p s = p 0 := by
  have hq : AnalyticAt ℂ (fun s => deriv p s/p s) 0 := hp.deriv.fun_div hp hp0
  have hF : AnalyticAt ℂ (fun s => p s * Complex.exp (s*(deriv p s/p s))) 0 :=
    hp.fun_mul ((analyticAt_id.fun_mul hq).cexp)
  have h1 := (hF.frequently_eq_iff_eventually_eq analyticAt_const).mp h
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and
    (hp.eventually_analyticAt.and (hq.eventually_analyticAt.and
      (hp.continuousAt.eventually_ne hp0))))
  set q := fun s => deriv p s/p s
  -- the logarithmic derivative solves a first order equation
  have h2 (s : ℂ) (hs : s ∈ ball (0:ℂ) r) : 2*q s + s*deriv q s = 0 := by
    obtain ⟨-,e2,e3,e4⟩ := hball s hs
    have h3 : (fun s => p s * Complex.exp (s*q s)) =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hs] with u hu using (hball u hu).1
    have h4 := (e2.differentiableAt.hasDerivAt.mul
      (((hasDerivAt_id' s).mul e3.differentiableAt.hasDerivAt).cexp))
    have h5 := h4.deriv.symm.trans (h3.deriv_eq.trans (deriv_const s 1))
    have h6 : deriv p s = p s * q s := by
      simp only [q]
      field_simp
    have h7 : p s * Complex.exp (s*q s) * (2*q s + s*deriv q s) = 0 := by
      rw [h6] at h5
      simp only [Pi.mul_apply] at h5
      linear_combination h5
    exact (mul_eq_zero.mp h7).resolve_left (mul_ne_zero e4 (Complex.exp_ne_zero _))
  have h3 (s : ℂ) (hs : s ∈ ball (0:ℂ) r) : HasDerivAt (fun s => s^2*q s) 0 s := by
    have h4 := ((hasDerivAt_id' s).fun_pow 2).fun_mul (hball s hs).2.2.1.differentiableAt.hasDerivAt
    refine h4.congr_deriv ?_
    have := h2 s hs
    push_cast
    linear_combination s*this
  obtain ⟨c,hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (fun s hs => (h3 s hs).differentiableAt.differentiableWithinAt) fun s hs => (h3 s hs).deriv
  have hc0 := hc 0 (mem_ball_self hr)
  have h4 (s : ℂ) (hs : s ∈ ball (0:ℂ) r) : q s = 0 := by
    by_cases hs0 : s = 0
    · have := h2 s hs
      rw [hs0] at this ⊢
      simpa using this
    · have h5 := hc s hs
      rw [← hc0] at h5
      have h6 : s^2*q s = 0 := by simpa using h5
      exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 2 hs0)
  have h5 (s : ℂ) (hs : s ∈ ball (0:ℂ) r) : deriv p s = 0 :=
    (div_eq_zero_iff.mp (h4 s hs)).resolve_right (hball s hs).2.2.2
  obtain ⟨d,hd⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (fun s hs => (hball s hs).2.1.differentiableAt.differentiableWithinAt) h5
  exact ⟨r,hr,fun s hs => (hd s hs).trans (hd 0 (mem_ball_self hr)).symm⟩

/-- Polynomials of equal degree with equal corrections at a sequence going to infinity. -/
theorem rootProd_eq (h0 : (0:ℂ) ∉ U) (hs : ∑ u ∈ U, k u = ∑ u ∈ U, n u)
    (hW : ∀ r : ℝ, ∃ w, r < ‖w‖ ∧ w ∉ U ∧ lead (rootProd U k) w = lead (rootProd U n) w) :
    rootProd U k = rootProd U n := by
  set p : ℂ → ℂ := fun s => farProd U k s/farProd U n s with hp
  have hdk := farProd_differentiable U k
  have hdn := farProd_differentiable U n
  have hk0 : farProd U k 0 ≠ 0 := farProd_zero h0
  have hn0 : farProd U n 0 ≠ 0 := farProd_zero h0
  have hpa : AnalyticAt ℂ p 0 := (hdk.analyticAt 0).fun_div (hdn.analyticAt 0) hn0
  have hA := tempered_rootProd U k
  have hB := tempered_rootProd U n
  have hpt {w : ℂ} (hw : w ≠ 0) (hwU : w ∉ U)
      (he : lead (rootProd U k) w = lead (rootProd U n) w) :
      p w⁻¹ * Complex.exp (w⁻¹*(deriv p w⁻¹/p w⁻¹)) = 1 := by
    have hAw := rootProd_ne k h0 hwU
    have hBw := rootProd_ne n h0 hwU
    have hfk : farProd U k w⁻¹ ≠ 0 := by
      rw [rootProd_far h0 hw] at hAw
      exact right_ne_zero_of_mul hAw
    have hfn : farProd U n w⁻¹ ≠ 0 := by
      rw [rootProd_far h0 hw] at hBw
      exact right_ne_zero_of_mul hBw
    have hpd : DifferentiableAt ℂ p w⁻¹ := (hdk _).fun_div (hdn _) hfn
    have hinv : HasDerivAt (fun z : ℂ => p z⁻¹) (deriv p w⁻¹ * -(w^2)⁻¹) w :=
      hpd.hasDerivAt.comp w (hasDerivAt_inv hw)
    have hp0 : p w⁻¹ ≠ 0 := div_ne_zero hfk hfn
    have h1 : rootProd U k =ᶠ[𝓝 w] fun z => rootProd U n z * p z⁻¹ := by
      have hc : ∀ᶠ z in 𝓝 w, farProd U n z⁻¹ ≠ 0 :=
        ((hdn.continuous.continuousAt.comp (continuousAt_inv₀ hw)).eventually_ne hfn)
      filter_upwards [eventually_ne_nhds hw, hc] with z hz hz'
      rw [rootProd_far h0 hz, rootProd_far h0 hz, hs]
      simp only [hp]
      rw [mul_assoc, mul_div_cancel₀ _ hz']
    rw [lead_congr h1, lead_mul (hB.an w).differentiableAt hinv.differentiableAt hBw hp0] at he
    have h2 := mul_left_cancel₀ (lead_ne hBw) (he.trans (mul_one _).symm)
    rw [lead, hinv.deriv] at h2
    rw [← h2]
    congr 2
    field_simp
  have hfreq : ∃ᶠ s in 𝓝[≠] (0:ℂ), p s * Complex.exp (s*(deriv p s/p s)) = 1 := by
    intro hcon
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hcon
    obtain ⟨w,hw,hwU,he⟩ := hW ε⁻¹
    have hw0 : 0 < ‖w‖ := (inv_pos.mpr hε).trans hw
    have hw' : w ≠ 0 := norm_pos_iff.mp hw0
    refine hball ⟨?_,inv_ne_zero hw'⟩ (hpt hw' hwU he)
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hw
  obtain ⟨r,hr,hconst⟩ := constant_of_lead hpa (div_ne_zero hk0 hn0) hfreq
  obtain ⟨r',hr',hne⟩ := Metric.eventually_nhds_iff_ball.mp
    (hdn.continuous.continuousAt.eventually_ne hn0)
  -- the two polynomials are proportional
  have hfar (z : ℂ) (hz : max r⁻¹ r'⁻¹ < ‖z‖) : rootProd U k z = p 0 * rootProd U n z := by
    have hz0 : 0 < ‖z‖ := (inv_pos.mpr hr).trans ((le_max_left _ _).trans_lt hz)
    have hz' : z ≠ 0 := norm_pos_iff.mp hz0
    have h1 : z⁻¹ ∈ ball (0:ℂ) r := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hr ((le_max_left _ _).trans_lt hz)
    have h2 : z⁻¹ ∈ ball (0:ℂ) r' := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hr' ((le_max_right _ _).trans_lt hz)
    have h3 := hne _ h2
    rw [← hconst _ h1, rootProd_far h0 hz', rootProd_far h0 hz', hs]
    simp only [hp]
    rw [mul_left_comm, div_mul_cancel₀ _ h3]
  have hall : rootProd U k = fun z => p 0 * rootProd U n z := by
    set z₀ : ℂ := ((max r⁻¹ r'⁻¹+1 : ℝ):ℂ) with hz₀
    have hpos : 0 < max r⁻¹ r'⁻¹ := (inv_pos.mpr hr).trans_le (le_max_left _ _)
    have h1 : max r⁻¹ r'⁻¹ < ‖z₀‖ := by
      rw [hz₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := z₀) (fun z _ => hA.an z)
      (fun z _ => analyticAt_const.fun_mul (hB.an z)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with z hz
    exact hfar z hz
  have h1 : p 0 = 1 := by
    have h2 := congrFun hall 0
    rw [hA.one, hB.one, mul_one] at h2
    exact h2.symm
  rw [hall]
  funext z
  rw [h1, one_mul]

variable {μ ν κ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ]

lemma tempered_M (hμ : IsCompact μ.support) : Tempered (M μ) :=
  ⟨M_entire hμ, M_zero, M_bound hμ⟩

omit [IsProbabilityMeasure μ] in
lemma ord_mirror (w : ℂ) : ord (mirror μ) w = ord μ (-w) := by
  have h : M (mirror μ) = M μ ∘ fun z => -z := funext fun z => mirror_M μ z
  have h1 : analyticOrderAt (M μ ∘ fun z => -z) w = analyticOrderAt (M μ) (-w) := by
    refine analyticOrderAt_comp_of_deriv_ne_zero analyticAt_id.neg ?_
    rw [show deriv (fun z : ℂ => -z) w = -1 from (hasDerivAt_neg w).deriv]
    norm_num
  rw [ord, ord, analyticOrderNatAt, analyticOrderNatAt, h, h1]

/-- The local factor of a law at a zero. -/
lemma exists_local (hμ : IsCompact μ.support) {w : ℂ} {m : ℕ} (h : ord μ w = m+1) :
    ∃ g, Local μ w m g := by
  have h1 : Order μ w (m+1) := h ▸ order_at hμ w
  obtain ⟨g,h2,h3,h4⟩ := h1.factor
  exact ⟨g,h1,h2,h3,h4⟩

/-- Cancellation of the common zero in an identity between transforms. -/
lemma cancel_local {w c : ℂ} {m : ℕ} {f₁ f₂ g₁ g₂ A B : ℂ → ℂ} (hA : ContinuousAt A w)
    (hB : ContinuousAt B w) (h1 : ContinuousAt g₁ w) (h2 : ContinuousAt g₂ w)
    (e1 : ∀ᶠ z in 𝓝 w, f₁ z = (z-w)^m*g₁ z) (e2 : ∀ᶠ z in 𝓝 w, f₂ z = (z-w)^m*g₂ z)
    (h : ∀ z, f₁ z * A z = Complex.exp (c*z) * (f₂ z * B z)) :
    (fun z => g₁ z * A z) =ᶠ[𝓝 w] fun z => Complex.exp (c*z) * (g₂ z * B z) := by
  have h3 : ∀ᶠ z in 𝓝[≠] w, g₁ z * A z = Complex.exp (c*z) * (g₂ z * B z) := by
    filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z a1 a2 hz
    have h4 := h z
    rw [a1, a2] at h4
    have h5 : (z-w)^m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    refine mul_left_cancel₀ h5 ?_
    linear_combination h4
  have h4 : g₁ w * A w = Complex.exp (c*w) * (g₂ w * B w) := by
    have hL : ContinuousAt (fun z => g₁ z * A z) w := h1.mul hA
    have hR : ContinuousAt (fun z => Complex.exp (c*z) * (g₂ z * B z)) w :=
      (by fun_prop : ContinuousAt (fun z => Complex.exp (c*z)) w).mul (h2.mul hB)
    exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (h3.mono fun z hz => hz.symm))
  filter_upwards [eventually_nhdsWithin_iff.mp h3] with z hz
  by_cases hzw : z = w
  · rw [hzw, h4]
  · exact hz hzw

/-- Two laws whose orders differ at finitely many points, with equal leading coefficients at
infinitely many of the others, have the same zeros. -/
theorem matching_of_lead (hμ : IsCompact μ.support) (hκ : IsCompact κ.support)
    (h0 : (0:ℂ) ∉ U) (hU : ∀ w ∉ U, ord μ w = ord κ w)
    (hs : ∑ u ∈ U, ord μ u = ∑ u ∈ U, ord κ u)
    (hW : ∀ r : ℝ, ∃ (w : ℂ) (m : ℕ) (g₁ g₂ : ℂ → ℂ), r < ‖w‖ ∧ w ∉ U ∧ Local μ w m g₁ ∧
      Local κ w m g₂ ∧ lead g₁ w = lead g₂ w) : Matching μ κ := by
  have hA := tempered_rootProd U (ord μ)
  have hB := tempered_rootProd U (ord κ)
  have htw : Twins (fun z => M μ z * rootProd U (ord κ) z) fun z => M κ z * rootProd U (ord μ) z := by
    refine ⟨(tempered_M hμ).mul hB,(tempered_M hκ).mul hA,fun w => ?_⟩
    have e1 := analyticOrderAt_mul (M_entire hμ w) (hB.an w)
    have e2 := analyticOrderAt_mul (M_entire hκ w) (hA.an w)
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [order_ord hμ, order_ord hκ]
    by_cases hw : w ∈ U
    · rw [rootProd_order _ h0 hw, rootProd_order _ h0 hw, add_comm]
    · rw [hU w hw, (hA.an w).analyticOrderAt_eq_zero.mpr (rootProd_ne _ h0 hw),
        (hB.an w).analyticOrderAt_eq_zero.mpr (rootProd_ne _ h0 hw)]
  obtain ⟨c,hc⟩ := htw.exp_factor
  have he : rootProd U (ord μ) = rootProd U (ord κ) := by
    refine rootProd_eq h0 hs fun r => ?_
    obtain ⟨w,m,g₁,g₂,h1,h2,h3,h4,h5⟩ := hW r
    refine ⟨w,h1,h2,?_⟩
    have hAw := rootProd_ne (ord μ) h0 h2
    have hBw := rootProd_ne (ord κ) h0 h2
    have h6 := cancel_local (hB.an w).continuousAt (hA.an w).continuousAt h3.an.continuousAt
      h4.an.continuousAt h3.eq h4.eq hc
    have h7 := lead_congr h6
    rw [lead_mul h3.an.differentiableAt (hB.an w).differentiableAt h3.ne hBw,
      lead_mul (g := fun z => Complex.exp (c*z)) (by fun_prop) (h4.an.differentiableAt.fun_mul (hA.an w).differentiableAt)
        (Complex.exp_ne_zero _) (mul_ne_zero h4.ne hAw), lead_exp, one_mul,
      lead_mul h4.an.differentiableAt (hA.an w).differentiableAt h4.ne hAw, h5] at h7
    exact (mul_left_cancel₀ (lead_ne h4.ne) h7).symm
  refine ⟨hμ,hκ,fun w => ?_⟩
  rw [order_ord hμ, order_ord hκ]
  by_cases hw : w ∈ U
  · rw [← rootProd_order (ord μ) h0 hw, ← rootProd_order (ord κ) h0 hw, he]
  · rw [hU w hw]

end MMSE.Symm
