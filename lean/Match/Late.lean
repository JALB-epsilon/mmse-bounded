import Bounded.Rates
import Contour.Critical

/-! Linear relations between terms and critical values, from small complex times to large real
times. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

lemma heat_moment (ρ : Measure ℝ) (T : ℝ) : heat ρ T = moment ρ 0 (-(T:ℂ)) := by
  funext z
  rw [moment_cheat, neg_neg, cheat_ofReal]

lemma heat_deriv {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support) (T : ℝ)
    (z : ℂ) : HasDerivAt (heat ρ T) (moment ρ 1 (-(T:ℂ)) z) z := by
  rw [heat_moment]
  exact moment_deriv hρ 0 _ z

lemma term_weight {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support) (T : ℝ)
    (z : ℂ) : term ρ (turn T ^ 2) z = weight ρ T z := by
  rw [term, weight, turn_sq, (heat_deriv hρ T z).deriv, gauss]
  congr 2
  rw [mul_neg, neg_div_neg_eq]

/-- The critical value at a real time. -/
def peak (ρ : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ := crit ρ (turn T,z/turn T)

variable {ι κ : Type*} [Fintype ι] [Finite κ] {ρ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ρ i)]
  {z : ι → ℂ → ℂ} {A E : κ → ι → ℂ}

/-- Linear relations between germs of zeros continue to large real times. -/
theorem late (hρ : ∀ i, IsCompact (ρ i).support) (hz : ∀ i, AnalyticAt ℂ (z i) 0)
    (hz0 : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ), moment (ρ i) 0 (t^2) (z i t) = 0)
    (hR0 : ∀ k, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∑ i, (A k i * term (ρ i) (t^2) (z i t) +
      E k i * crit (ρ i) (t,z i t/t)) = 0) :
    ∃ (t₀ : ℝ) (Z : ι → ℝ → ℂ), 0 < t₀ ∧ (∀ i, ContinuousOn (Z i) (Ici t₀)) ∧
      (∀ i, ∀ T ∈ Ici t₀, heat (ρ i) T (Z i T) = 0) ∧
      (∀ k, ∀ T ∈ Ioi t₀, ∑ i, (A k i * weight (ρ i) T (Z i T) +
        E k i * peak (ρ i) T (Z i T)) = 0) ∧
      ∀ i j, ρ i = ρ j → (∀ᶠ t in 𝓝[≠] (0:ℂ), z i t ≠ z j t) → ∀ T ∈ Ici t₀,
        deriv (heat (ρ i) T) (Z i T) ≠ 0 → Z i T ≠ Z j T := by
  have hd : ∀ (k : κ) (t : ℂ), t ≠ 0 → ∀ v : ι → ℂ, DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) =>
      ∑ i, (A k i * term (ρ i) (q.1^2) (q.2 i) + E k i * crit (ρ i) (q.1,q.2 i/q.1))) (t,v) := by
    intro k t ht v
    have hv (i : ι) : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) => q.2 i) (t,v) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).comp
        (ContinuousLinearMap.snd ℂ ℂ (ι → ℂ))).differentiableAt
    have hf : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) => q.1) (t,v) := differentiableAt_fst
    have hq {f g : ℂ × (ι → ℂ) → ℂ} (h1 : DifferentiableAt ℂ f (t,v))
        (h2 : DifferentiableAt ℂ g (t,v)) (h3 : g (t,v) ≠ 0) :
        DifferentiableAt ℂ (fun q => f q/g q) (t,v) := by
      simp only [div_eq_mul_inv]
      exact h1.fun_mul (h2.fun_inv h3)
    refine DifferentiableAt.fun_sum fun i _ => ?_
    refine ((DifferentiableAt.mul ?_ ?_).const_mul (A k i)).add
      (DifferentiableAt.const_mul ?_ (E k i))
    · unfold gauss
      have h1 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) => -(q.2 i)^2/(2*q.1^2)) (t,v) :=
        hq ((hv i).fun_pow 2).fun_neg ((hf.fun_pow 2).const_mul 2)
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht))
      exact h1.cexp
    · exact (analytic_moment (hρ i) 1 (t^2,v i)).differentiableAt.comp (t,v)
        (f := fun q : ℂ × (ι → ℂ) => (q.1^2,q.2 i))
        ((hf.fun_pow 2).prodMk (hv i))
    · exact (crit_differentiable (hρ i) (t,v i/t)).comp (t,v)
        (f := fun q : ℂ × (ι → ℂ) => (q.1,q.2 i/q.1))
        (hf.prodMk (hq (hv i) hf ht))
  obtain ⟨t₀,Z,h1,h2,h3,h4,h5⟩ := continue_germs (R := fun k t v =>
    ∑ i, (A k i * term (ρ i) (t^2) (v i) + E k i * crit (ρ i) (t,v i/t))) hρ hz hz0 hd hR0
  refine ⟨t₀,Z,h1,h2,h3,fun k T hT => ?_,h5⟩
  have h6 := h4 k T hT
  simp only [term_weight (hρ _)] at h6
  exact h6

end MMSE.Symm
