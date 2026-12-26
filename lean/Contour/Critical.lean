import Contour.Continue
import Mathlib.Analysis.Complex.HasPrimitives

/-! Critical values along zeros. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low

lemma exists_arc : ∃ Φ : ℂ → ℂ, ∀ u, HasDerivAt Φ (Complex.exp (-(u^2)/2)) u := by
  have h : Differentiable ℂ fun u : ℂ => Complex.exp (-(u^2)/2) := by fun_prop
  obtain ⟨Φ,hΦ⟩ := h.isExactOn_univ
  exact ⟨Φ, fun u => hΦ u (mem_univ u)⟩

/-- A primitive of the Gaussian function. -/
def arc : ℂ → ℂ := exists_arc.choose

lemma arc_deriv (u : ℂ) : HasDerivAt arc (Complex.exp (-(u^2)/2)) u := exists_arc.choose_spec u

lemma arc_differentiable : Differentiable ℂ arc := fun u => (arc_deriv u).differentiableAt

/-- The primitive in the variables `t` and `y = z / t`. -/
def crit (μ : Measure ℝ) (q : ℂ × ℂ) : ℂ := ∫ x : ℝ, arc (q.1*x-q.2) ∂μ

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem crit_fderiv (hμ : IsCompact μ.support) (q : ℂ × ℂ) :
    HasFDerivAt (crit μ) (∫ x : ℝ, Complex.exp (-((q.1*x-q.2)^2)/2) •
      ((x:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ) ∂μ) q := by
  obtain ⟨K,hK0,hK⟩ := exists_width hμ
  have hc : Continuous fun p : (ℂ × ℂ) × ℝ => Complex.exp (-((p.1.1*p.2-p.1.2)^2)/2) •
      ((p.2:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ) := by fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall q 1).prod
    (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn hc.continuousOn
  have ha : Continuous arc := arc_differentiable.continuous
  have hF (p : ℂ × ℂ) : Continuous fun x : ℝ => arc (p.1*x-p.2) := by fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F := fun (p : ℂ × ℂ) (x : ℝ) => arc (p.1*x-p.2))
    (F' := fun (p : ℂ × ℂ) (x : ℝ) => Complex.exp (-((p.1*x-p.2)^2)/2) •
      ((x:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ))
    (bound := fun _ => C) (closedBall_mem_nhds q one_pos)
    (Eventually.of_forall fun p => (hF p).aestronglyMeasurable) ?_ ?_ ?_ (integrable_const _) ?_
  · obtain ⟨D,hD⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (hF q).continuousOn
    exact Integrable.mono' (integrable_const D) (hF q).aestronglyMeasurable
      (hK.mono fun x hx => hD x (abs_le.mp hx))
  · exact (hc.comp (f := fun x : ℝ => (q,x)) (by fun_prop)).aestronglyMeasurable
  · exact hK.mono fun x hx p hp => hC (p,x) ⟨hp, abs_le.mp hx⟩
  · refine Eventually.of_forall fun x p _ => ?_
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1*(x:ℂ)-p.2)
        ((x:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
      (hasFDerivAt_fst.mul_const (x:ℂ)).sub hasFDerivAt_snd
    exact (arc_deriv _).comp_hasFDerivAt p h1

lemma crit_differentiable (hμ : IsCompact μ.support) : Differentiable ℂ (crit μ) :=
  fun q => (crit_fderiv hμ q).differentiableAt

/-- At a zero the time derivative of the critical value is the term of the contour identity. -/
theorem crit_curve (hμ : IsCompact μ.support) {z : ℂ → ℂ} {z' t : ℂ} (ht : t ≠ 0)
    (hz : HasDerivAt z z' t) (h0 : moment μ 0 (t^2) (z t) = 0) :
    HasDerivAt (fun t => crit μ (t,z t/t)) (term μ (t^2) (z t)) t := by
  obtain ⟨K,hK0,hK⟩ := exists_width hμ
  have hy := hz.div (hasDerivAt_id t) ht
  have h1 := (crit_fderiv hμ (t,z t/t)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk hy)
  refine h1.congr_deriv ?_
  set y' := (z' * id t - z t * 1) / id t ^ 2
  have hc : Continuous fun x : ℝ => Complex.exp (-((t*x-z t/t)^2)/2) •
      ((x:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ) := by fun_prop
  have hint {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
      Integrable f μ := by
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      hf.continuousOn
    exact Integrable.mono' (integrable_const D) (hf.aestronglyMeasurable)
      (hK.mono fun x hx => hD x (abs_le.mp hx))
  refine (ContinuousLinearMap.integral_apply (hint hc) (1,y')).trans ?_
  have h2 (x : ℝ) : (Complex.exp (-((t*x-z t/t)^2)/2) •
      ((x:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ)) (1,y') =
      gauss (t^2) (z t) * (tilt (t^2) (z t) x * (x:ℂ)^1) -
        y' * gauss (t^2) (z t) * (tilt (t^2) (z t) x * (x:ℂ)^0) := by
    have h3 : Complex.exp (-((t*x-z t/t)^2)/2) = gauss (t^2) (z t) * tilt (t^2) (z t) x := by
      unfold gauss tilt
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, h3]
    ring
  have ht1 : Continuous fun x : ℝ => tilt (t^2) (z t) x := by unfold tilt; fun_prop
  simp only [h2]
  have e (c : ℂ) (k : ℕ) : ∫ x : ℝ, c * (tilt (t^2) (z t) x * (x:ℂ)^k) ∂μ =
      c * moment μ k (t^2) (z t) := integral_const_mul _ _
  rw [integral_sub (hint (by fun_prop)) (hint (by fun_prop)), e, e, h0, mul_zero, sub_zero, term]

/-- On a ray to time zero the critical value only depends on the initial point. -/
theorem crit_ray (hμ : IsCompact μ.support) {w a : ℂ} {x : ℂ → ℂ} (hw : w ≠ 0)
    (hx : Tendsto x (𝓝 0) (𝓝 a)) :
    Tendsto (fun r : ℝ => crit μ (ray w r,(w+ray w r*x (ray w r))/ray w r) - arc (-r)) atTop
      (𝓝 0) := by
  obtain ⟨K,hK0,hK⟩ := exists_width hμ
  set C := K + (‖a‖+1) with hC
  have h1 : ∀ᶠ r : ℝ in atTop, ‖ray w r‖ ≤ 1 := by
    have := (ray_limit w).norm
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  have h2 : ∀ᶠ r : ℝ in atTop, ‖x (ray w r)‖ ≤ ‖a‖+1 :=
    (hx.comp (ray_limit w)).norm.eventually (ge_mem_nhds (by linarith))
  have h3 : Tendsto (fun r : ℝ => Real.exp (-(r^2)/2+C*r+C^2/2) * C) atTop (𝓝 0) := by
    have h4 : Tendsto (fun r : ℝ => -(r^2)/2+C*r+C^2/2) atTop atBot := by
      have h5 : Tendsto (fun r : ℝ => r*(r/2-C)) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
          (tendsto_id.atTop_div_const two_pos))
      have h6 := tendsto_atBot_add_const_right atTop (C^2/2) (tendsto_neg_atTop_atBot.comp h5)
      refine h6.congr fun r => ?_
      simp only [Function.comp]
      ring
    simpa using (Real.tendsto_exp_atBot.comp h4).mul_const C
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [h1,h2,eventually_gt_atTop 0] with r h4 h5 hr
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hray : ray w r ≠ 0 := div_ne_zero hw hr'
  set t := ray w r
  have hy : (w+t*x t)/t = r + x t := by
    have : w/t = r := by simp only [t, ray]; field_simp
    rw [add_div, this, mul_div_cancel_left₀ _ hray]
  -- one point of the law
  have hpt (s : ℝ) (hs : |s| ≤ K) : ‖arc (t*s-(w+t*x t)/t) - arc (-r)‖ ≤
      Real.exp (-(r^2)/2+C*r+C^2/2) * C := by
    have h6 : ‖t*s-x t‖ ≤ C := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : ‖t‖*|s| ≤ 1*K := by gcongr
      linarith
    have hC0 : 0 ≤ C := by positivity
    have h7 := (convex_closedBall (-(r:ℂ)) C).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := arc) (f' := fun u => Complex.exp (-(u^2)/2))
      (C := Real.exp (-(r^2)/2+C*r+C^2/2)) (x := -(r:ℂ)) (y := t*s-(w+t*x t)/t)
      (fun u _ => (arc_deriv u).hasDerivWithinAt) (fun u hu => ?_)
      (mem_closedBall_self hC0) (by
        rw [mem_closedBall_iff_norm, hy, show t*s-(r+x t)- -(r:ℂ) = t*s-x t by ring]
        exact h6)
    · refine h7.trans ?_
      rw [hy, show t*s-(r+x t)- -(r:ℂ) = t*s-x t by ring]
      gcongr
    · rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have h8 : ‖u+r‖ ≤ C := by
        have := mem_closedBall_iff_norm.mp hu
        rwa [sub_neg_eq_add] at this
      set v := u+r with hv
      have hu' : u = v - r := by rw [hv]; ring
      have hre : (-(u^2)/2).re = (-(r^2)+2*r*v.re-v.re^2+v.im^2)/2 := by
        have : (-(u^2)/2) = ((-(1:ℝ)/2 : ℝ):ℂ) * ((v-r)*(v-r)) := by rw [hu']; push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.mul_re]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        ring
      have h9 := (Complex.abs_re_le_norm v).trans h8
      have h10 := (Complex.abs_im_le_norm v).trans h8
      have h11 : v.im^2 ≤ C^2 := sq_le_sq' (abs_le.mp h10).1 (abs_le.mp h10).2
      rw [hre]
      nlinarith [(abs_le.mp h9).2, sq_nonneg v.re]
  have hcont : Continuous fun s : ℝ => arc (t*s-(w+t*x t)/t) := by
    have := arc_differentiable.continuous
    fun_prop
  have hint : Integrable (fun s : ℝ => arc (t*s-(w+t*x t)/t)) μ := by
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact Integrable.mono' (integrable_const D) hcont.aestronglyMeasurable
      (hK.mono fun x hx => hD x (abs_le.mp hx))
  have h12 : crit μ (t,(w+t*x t)/t) - arc (-r) =
      ∫ s : ℝ, (arc (t*s-(w+t*x t)/t) - arc (-r)) ∂μ := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [h12]
  have h13 := norm_integral_le_of_norm_le_const (hK.mono hpt)
  rwa [probReal_univ, mul_one] at h13

lemma punctured_preconnected {r : ℝ} (hr : 0 < r) : IsPreconnected (ball (0:ℂ) r \ {0}) := by
  have h : ball (0:ℂ) r \ {0} = Complex.exp '' {z : ℂ | z.re < Real.log r} := by
    ext z
    simp only [mem_diff, mem_ball_zero_iff, mem_singleton_iff, mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨Complex.log z, ?_, Complex.exp_log h2⟩
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr h2) h1
    · rintro ⟨u,hu,rfl⟩
      refine ⟨?_, Complex.exp_ne_zero u⟩
      rw [Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hr).mp hu
  rw [h]
  exact ((convex_halfSpace_re_lt _).isPreconnected).image _ Complex.continuous_exp.continuousOn

/-- Zeros with equal terms and the same initial point have equal critical values. -/
theorem crit_match (hμ : IsCompact μ.support) (hν : IsCompact ν.support) {w : ℂ} {x y : ℂ → ℂ}
    (hw : w ≠ 0) (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hx0 : ∀ᶠ t in 𝓝[≠] (0:ℂ), moment μ 0 (t^2) (w+t*x t) = 0)
    (hy0 : ∀ᶠ t in 𝓝[≠] (0:ℂ), moment ν 0 (t^2) (w+t*y t) = 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), term μ (t^2) (w+t*x t) = term ν (t^2) (w+t*y t)) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), crit μ (t,(w+t*x t)/t) = crit ν (t,(w+t*y t)/t) := by
  have hxd := hx.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hyd := hy.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hxd.and (hyd.and (hx0.and (hy0.and h))))
  have hopen : IsOpen (ball (0:ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hder (t : ℂ) (ht : t ∈ ball (0:ℂ) r \ {0}) :
      HasDerivAt (fun t => crit μ (t,(w+t*x t)/t) - crit ν (t,(w+t*y t)/t)) 0 t := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := hball ⟨ht.1,ht.2⟩
    have hz (f : ℂ → ℂ) (hf : AnalyticAt ℂ f t) :
        HasDerivAt (fun t => w+t*f t) (1*f t+t*deriv f t) t :=
      ((hasDerivAt_id t).mul hf.differentiableAt.hasDerivAt).const_add w
    have h6 := (crit_curve hμ ht.2 (hz x h1) h3).sub (crit_curve hν ht.2 (hz y h2) h4)
    rwa [h5, sub_self] at h6
  obtain ⟨c,hc⟩ := hopen.exists_is_const_of_deriv_eq_zero (punctured_preconnected hr)
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv)
  have h1 := (crit_ray hμ hw hx.continuousAt.tendsto).sub (crit_ray hν hw hy.continuousAt.tendsto)
  have hmem : ball (0:ℂ) r \ {0} ∈ 𝓝[≠] (0:ℂ) :=
    Metric.mem_nhdsWithin_iff.mpr ⟨r,hr,fun t ht => ht⟩
  have h2 : c = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (f := atTop (α := ℝ))) ?_ |>.trans (sub_zero 0)
    refine h1.congr' ?_
    filter_upwards [(ray_punctured hw).eventually hmem] with s hs
    rw [← hc _ hs]
    ring
  filter_upwards [hmem] with t ht
  have h3 := hc t ht
  rw [h2] at h3
  exact sub_eq_zero.mp h3

end MMSE.Symm
