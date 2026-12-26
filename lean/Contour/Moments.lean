import Contour.NCRepresentation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

/-! # Multiplicity and derivatives of the tilted transform -/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℂ} {m : ℕ}

def M (μ : Measure ℝ) := moment μ 0 0

@[simp] lemma M_zero : M μ 0 = 1 := by simp [M, moment, SamplingLaw.CompactLaw.tilt]

lemma entire (hμ : IsCompact μ.support) (k : ℕ) (s z : ℂ) :
    AnalyticAt ℂ (moment μ k s) z :=
  (analytic_moment hμ k (s,z)).comp' (f:=fun z => (s,z)) (analyticAt_const.prod analyticAt_id)

lemma M_entire (hμ : IsCompact μ.support) (z : ℂ) : AnalyticAt ℂ (M μ) z := entire hμ 0 0 z

lemma not_top (hμ : IsCompact μ.support) (w : ℂ) : analyticOrderAt (M μ) w ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ (M_entire hμ)]
  intro h
  have hh := congrFun h 0
  simp at hh

lemma moment_deriv (hμ : IsCompact μ.support) (k : ℕ) (s z : ℂ) :
    HasDerivAt (moment μ k s) (moment μ (k+1) s z) z := by
  let F : ℂ → ℝ → ℂ := fun u x => SamplingLaw.CompactLaw.tilt s u x * (x:ℂ)^k
  let D : ℂ → ℝ → ℂ := fun u x => SamplingLaw.CompactLaw.tilt s u x * (x:ℂ)^(k+1)
  have hc : Continuous (Function.uncurry D) := by unfold D Function.uncurry SamplingLaw.CompactLaw.tilt; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hμ).exists_bound_of_continuousOn
    hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (closedBall_mem_nhds z zero_lt_one) ?_ (compact_int hμ ?_) ?_ ?_ (integrable_const C) ?_).2
  · exact Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by unfold F SamplingLaw.CompactLaw.tilt; fun_prop)
  · unfold F SamplingLaw.CompactLaw.tilt
    fun_prop
  · exact Continuous.aestronglyMeasurable (by unfold D SamplingLaw.CompactLaw.tilt; fun_prop)
  · filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx
    exact fun u hu => hC (u,x) ⟨hu,hx⟩
  · refine ae_of_all _ fun x u _ => ?_
    have he := (((hasDerivAt_id' u).const_mul (x:ℂ)).sub_const (s*(x:ℂ)^2/2)).cexp
    unfold F D SamplingLaw.CompactLaw.tilt
    convert he.mul_const ((x:ℂ)^k) using 1
    rw [pow_succ]
    ring

lemma iterated (hμ : IsCompact μ.support) (m : ℕ) :
    iteratedDeriv m (M μ) = moment μ m 0 := by
  induction m with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (moment_deriv hμ m 0 z).deriv

structure Order (μ : Measure ℝ) (w : ℂ) (m : ℕ) : Prop where
  compact : IsCompact μ.support
  eq : analyticOrderAt (M μ) w = m

theorem order_at (hμ : IsCompact μ.support) (w : ℂ) :
    Order μ w (analyticOrderNatAt (M μ) w) :=
  ⟨hμ, (Nat.cast_analyticOrderNatAt (not_top hμ w)).symm⟩

lemma Order.low (h : Order μ w m) (k : ℕ) (hk : k < m) :
    moment μ k 0 w = 0 := by
  rw [← iterated h.compact]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (n:=m) (M_entire h.compact w)).mp h.eq.ge k hk

lemma Order.high (h : Order μ w m) : moment μ m 0 w ≠ 0 := by
  intro he
  have bad : ((m+1:ℕ) : ℕ∞) ≤ analyticOrderAt (M μ) w := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (M_entire h.compact w)]
    intro i hi
    rw [iterated h.compact]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact h.low i hlt
    · exact he
  rw [h.eq] at bad
  exact (Nat.not_succ_le_self m) (ENat.coe_le_coe.mp bad)

lemma Order.factor (h : Order μ w m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g w ≠ 0 ∧
      ∀ᶠ z in 𝓝 w, M μ z = (z-w)^m * g z :=
  (M_entire h.compact w).analyticOrderAt_eq_natCast.mp h.eq

end MMSE.Symm
