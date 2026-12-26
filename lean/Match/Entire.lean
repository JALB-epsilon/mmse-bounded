import Match.Leading

/-! Entire functions of exponential type with the same zeros. -/

noncomputable section
open MeasureTheory Metric Set Filter Real InnerProductSpace
open scoped Topology
namespace MMSE.Symm

/-- An entire function of exponential type with value one at zero. -/
structure Tempered (f : ℂ → ℂ) : Prop where
  an : ∀ z, AnalyticAt ℂ f z
  one : f 0 = 1
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ z, log ‖f z‖ ≤ B * ‖z‖

local instance : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal

variable {f g : ℂ → ℂ} {R : ℝ} {z w : ℂ}

lemma Tempered.on (hf : Tempered f) : AnalyticOnNhd ℂ f univ := fun z _ => hf.an z

lemma Tempered.not_top (hf : Tempered f) (w : ℂ) : analyticOrderAt f w ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ hf.an]
  intro h
  have hh := congrFun h 0
  rw [hf.one] at hh
  exact one_ne_zero hh

lemma Tempered.eventually_ne (hf : Tempered f) (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, f u ≠ 0 :=
  (hf.an z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    fun h => hf.not_top z (analyticOrderAt_eq_top.mpr h)

lemma Tempered.mul (hf : Tempered f) (hg : Tempered g) : Tempered fun z => f z * g z := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  obtain ⟨C,hC,hc⟩ := hg.bound
  refine ⟨fun z => (hf.an z).fun_mul (hg.an z), by rw [hf.one, hg.one, one_mul], B+C, by linarith,
    fun z => ?_⟩
  by_cases h1 : f z = 0
  · rw [h1, zero_mul, norm_zero, log_zero]; positivity
  by_cases h2 : g z = 0
  · rw [h2, mul_zero, norm_zero, log_zero]; positivity
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2), add_mul]
  exact add_le_add (hb z) (hc z)

lemma Tempered.const : Tempered fun _ => 1 :=
  ⟨fun _ => analyticAt_const, rfl, 1, le_rfl, fun z => by simp⟩

lemma Tempered.pow (hf : Tempered f) (n : ℕ) : Tempered fun z => f z ^ n := by
  induction n with
  | zero => simpa using Tempered.const
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma tempered_line (w : ℂ) : Tempered fun z => 1-z/w := by
  refine ⟨fun z => analyticAt_const.sub (analyticAt_id.div_const), by simp, ‖w‖⁻¹+1,
    by have := inv_nonneg.mpr (norm_nonneg w); linarith, fun z => ?_⟩
  by_cases h : 1-z/w = 0
  · rw [h, norm_zero, log_zero]; positivity
  have h1 : ‖1-z/w‖ ≤ 1+‖z‖*‖w‖⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, div_eq_mul_inv]
  have h2 : log ‖1-z/w‖ ≤ ‖1-z/w‖-1 := log_le_sub_one_of_pos (norm_pos_iff.mpr h)
  nlinarith [norm_nonneg z]

/-- The quotient, extended to common zeros. -/
def quot (f g : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) fun u => f u/g u

/-- Tempered functions with the same zeros. -/
structure Twins (f g : ℂ → ℂ) : Prop where
  left : Tempered f
  right : Tempered g
  eq : ∀ z, analyticOrderAt f z = analyticOrderAt g z

namespace Twins
variable (h : Twins f g)
include h

lemma value (hz : g z ≠ 0) : quot f g z = f z/g z :=
  (((h.left.an z).continuousAt.tendsto.div (h.right.an z).continuousAt.tendsto hz).mono_left
    nhdsWithin_le_nhds).limUnder_eq

lemma origin : quot f g 0 = 1 := by
  rw [h.value (by rw [h.right.one]; exact one_ne_zero), h.left.one, h.right.one, div_one]

lemma local_form (z : ℂ) : AnalyticAt ℂ (quot f g) z ∧ quot f g z ≠ 0 := by
  have hn := (Nat.cast_analyticOrderNatAt (h.right.not_top z)).symm
  obtain ⟨p,hp,hp0,hp'⟩ := (h.left.an z).analyticOrderAt_eq_natCast.mp ((h.eq z).trans hn)
  obtain ⟨q,hq,hq0,hq'⟩ := (h.right.an z).analyticOrderAt_eq_natCast.mp hn
  have he : ∀ᶠ u in 𝓝[≠] z, f u/g u = p u/q u := by
    filter_upwards [hp'.filter_mono nhdsWithin_le_nhds, hq'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hv hne
    rw [hu, hv, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr (show u ≠ z from hne)))]
  have hl : Tendsto (fun u => f u/g u) (𝓝[≠] z) (𝓝 (p z/q z)) :=
    ((hp.continuousAt.tendsto.div hq.continuousAt.tendsto hq0).mono_left
      nhdsWithin_le_nhds).congr' (he.mono fun u hu => hu.symm)
  have hval : quot f g z = p z/q z := hl.limUnder_eq
  refine ⟨(hp.div hq hq0).congr ?_, hval ▸ div_ne_zero hp0 hq0⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (he.and (h.right.eventually_ne z))] with u hu
  by_cases heq : u = z
  · subst u
    exact hval.symm
  exact (hu heq).1.symm.trans (h.value (hu heq).2).symm

lemma product (z : ℂ) : quot f g z * g z = f z := by
  by_cases hz : g z = 0
  · have hf : f z = 0 := by
      by_contra hne
      exact (h.right.an z).analyticOrderAt_eq_zero.mp
        ((h.eq z).symm.trans ((h.left.an z).analyticOrderAt_eq_zero.mpr hne)) hz
    rw [hz, mul_zero, hf]
  rw [h.value hz, div_mul_cancel₀ _ hz]

lemma linear_bound : ∃ B : ℝ, 0 < B ∧ ∀ R ≥ 1,
    circleAverage (fun z => |log ‖quot f g z‖|) 0 R ≤ B * R := by
  obtain ⟨B,hB,hb⟩ := h.left.bound
  obtain ⟨C,hC,hc⟩ := h.right.bound
  refine ⟨2*B+2*C,by linarith,fun R hr => ?_⟩
  have hi : CircleIntegrable (fun z => log ‖f z‖) 0 R :=
    circleIntegrable_log_norm_meromorphicOn (h.left.on.mono (subset_univ _)).meromorphicOn
  have hj : CircleIntegrable (fun z => log ‖g z‖) 0 R :=
    circleIntegrable_log_norm_meromorphicOn (h.right.on.mono (subset_univ _)).meromorphicOn
  have hcod {F : ℂ → ℂ} (hF : Tempered F) : ∀ᶠ z in codiscrete ℂ, F z ≠ 0 :=
    hF.on.preimage_zero_mem_codiscrete (x := 0) (by rw [hF.one]; exact one_ne_zero)
  have he : circleAverage (fun z => |log ‖quot f g z‖|) 0 R =
      circleAverage (fun z => |log ‖f z‖ - log ‖g z‖|) 0 R := by
    refine circleAverage_congr_codiscreteWithin ?_ (by linarith)
    apply EventuallyEq.filter_mono _ (codiscreteWithin.mono (subset_univ _))
    filter_upwards [hcod h.left, hcod h.right] with z h1 h2
    rw [h.value h2, norm_div, log_div (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]
  rw [he, add_mul]
  have hs : CircleIntegrable (fun z => |log ‖f z‖ - log ‖g z‖|) 0 R := by
    simp only [sub_eq_add_neg]
    exact (hi.add hj.neg).abs
  refine (circleAverage_mono hs (hi.abs.add hj.abs) (fun z _ => abs_sub _ _)).trans ?_
  rw [circleAverage_add hi.abs hj.abs]
  exact add_le_add (abs_mean h.left.on h.left.one hB hb hr)
    (abs_mean h.right.on h.right.one hC hc hr)

lemma scale (w : ℂ) : quot f g (2*w) = quot f g w ^ 2 := by
  have hn (z : ℂ) : quot f g z ≠ 0 := (h.local_form z).2
  have hd : Differentiable ℂ (quot f g) := fun z => (h.local_form z).1.differentiableAt
  have hharm : HarmonicOnNhd (fun z => log ‖quot f g z‖) univ := fun z _ =>
    (h.local_form z).1.harmonicAt_log_norm (h.local_form z).2
  let G := fun z => quot f g (2*z) / quot f g z ^ 2
  have hg : Differentiable ℂ G :=
    (hd.comp (differentiable_const _ |>.mul differentiable_id)).div (hd.pow 2)
      (fun z => pow_ne_zero _ (hn z))
  have hm (z : ℂ) : ‖G z‖ = 1 := by
    have hp := scale_zero hharm z h.linear_bound
    simp only [h.origin, norm_one, Real.log_one, add_zero] at hp
    apply Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr
      (div_ne_zero (hn _) (pow_ne_zero _ (hn z))))
    rw [norm_div, norm_pow, Real.log_div (norm_ne_zero_iff.mpr (hn _))
       (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn _))), Real.log_pow, Nat.cast_ofNat]
    exact hp
  have hb : Bornology.IsBounded (range G) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hm z).le
  have hv := hg.apply_eq_apply_of_bounded hb w 0
  have ho : G 0 = 1 := by simp [G,h.origin]
  rw [ho] at hv
  exact (div_eq_one_iff_eq (pow_ne_zero _ (hn w))).mp hv

/-- **Factorization.** The quotient is an exponential. -/
theorem exp_factor : ∃ c : ℂ, ∀ z, f z = Complex.exp (c*z) * g z := by
  refine ⟨deriv (quot f g) 0, fun z => ?_⟩
  rw [← exponential (fun z => (h.local_form z).1.differentiableAt)
    (fun z => (h.local_form z).2) h.origin h.scale z, h.product]

end Twins

/-- A normalized polynomial with prescribed zeros. -/
def rootProd (U : Finset ℂ) (k : ℂ → ℕ) (z : ℂ) : ℂ := ∏ u ∈ U, (1-z/u)^(k u)

lemma tempered_rootProd (U : Finset ℂ) (k : ℂ → ℕ) : Tempered (rootProd U k) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa [rootProd] using Tempered.const
  | insert u U hu ih =>
    have h := ((tempered_line u).pow (k u)).mul ih
    have he : rootProd (insert u U) k = fun z => (1-z/u)^(k u) * rootProd U k z :=
      funext fun z => Finset.prod_insert hu
    rwa [he]

lemma rootProd_ne {U : Finset ℂ} (k : ℂ → ℕ) (h0 : (0:ℂ) ∉ U) (hw : w ∉ U) :
    rootProd U k w ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ fun h => hw ?_
  have hu0 : u ≠ 0 := fun h => h0 (h ▸ hu)
  rwa [(div_eq_one_iff_eq hu0).mp (sub_eq_zero.mp h).symm]

lemma rootProd_order {U : Finset ℂ} (k : ℂ → ℕ) (h0 : (0:ℂ) ∉ U) (hw : w ∈ U) :
    analyticOrderAt (rootProd U k) w = k w := by
  classical
  have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
  have h1 : rootProd U k = (fun z => (1-z/w)^(k w)) * rootProd (U.erase w) k := by
    funext z
    exact (Finset.mul_prod_erase U (fun u => (1-z/u)^(k u)) hw).symm
  have h2 : analyticOrderAt (rootProd (U.erase w) k) w = 0 :=
    ((tempered_rootProd _ k).an w).analyticOrderAt_eq_zero.mpr
      (rootProd_ne k (fun h => h0 (Finset.mem_of_mem_erase h)) (Finset.notMem_erase w U))
  have h3 : analyticOrderAt (fun z => (1-z/w)^(k w)) w = k w := by
    rw [(((tempered_line w).pow (k w)).an w).analyticOrderAt_eq_natCast]
    refine ⟨fun _ => (-w⁻¹)^(k w), analyticAt_const, pow_ne_zero _ (neg_ne_zero.mpr
      (inv_ne_zero hw0)), Eventually.of_forall fun z => ?_⟩
    rw [smul_eq_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  rw [h1, analyticOrderAt_mul (((tempered_line w).pow (k w)).an w) ((tempered_rootProd _ k).an w),
    h2, h3, add_zero]

end MMSE.Symm
