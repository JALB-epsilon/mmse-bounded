import Contour.Dilation

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm

/-! # The quotient of two compact transforms with the same divisor -/

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma double_log {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hn : ∀ z, f z ≠ 0) (he : ∀ z, f (2*z) = f z ^ 2) (z : ℂ) :
    deriv f (2*z) / f (2*z) = deriv f z / f z := by
  have h1 : HasDerivAt (fun z => f (2*z)) (deriv f (2*z) * (2*1)) z :=
    (hd (2*z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul 2)
  have h2 := ((hd z).hasDerivAt.pow 2)
  rw [show (fun z => f (2*z)) = (fun z => f z ^ 2) from funext he] at h1
  have hv := h1.unique h2
  norm_num at hv
  rw [he z]
  field_simp [hn z]
  linear_combination hv / 2

lemma exponential {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hn : ∀ z, f z ≠ 0) (ho : f 0 = 1)
    (he : ∀ z, f (2*z) = f z ^ 2) (z : ℂ) :
    f z = Complex.exp (deriv f 0 * z) := by
  have hc : Continuous (fun x => deriv f x / f x) :=
    ((hd.contDiff : ContDiff ℂ 1 f).continuous_deriv le_rfl).div hd.continuous hn
  have eq (x : ℂ) : deriv f x = deriv f 0 * f x := by
    have ht : Tendsto (fun n : ℕ => x*(2:ℂ)⁻¹^n) atTop (𝓝 0) := by
      have hh := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x:=(2:ℂ)⁻¹) (by norm_num)
      simpa using hh.const_mul x
    have he' (n : ℕ) : deriv f (x*(2:ℂ)⁻¹^n) / f (x*(2:ℂ)⁻¹^n) = deriv f x / f x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← double_log hd hn he, pow_succ, show 2*(x*((2:ℂ)⁻¹^n*2⁻¹)) = x*(2:ℂ)⁻¹^n by ring]
        exact ih
    have hv := (hc.tendsto 0).comp ht
    simp only [ho,div_one,Function.comp_def,he'] at hv
    exact (div_eq_iff (hn x)).mp (tendsto_nhds_unique tendsto_const_nhds hv)
  let g := fun x => f x / Complex.exp (deriv f 0 * x)
  have hg (x : ℂ) : HasDerivAt g 0 x := by
    have h := (hd x).hasDerivAt.div (((hasDerivAt_id' x).const_mul (deriv f 0)).cexp)
      (Complex.exp_ne_zero _)
    rw [eq x, show deriv f 0 * f x * Complex.exp (deriv f 0 * x) -
      f x * (Complex.exp (deriv f 0 * x) * (deriv f 0 * 1)) = 0 by ring,zero_div] at h
    exact h
  have hx := is_const_of_deriv_eq_zero (f:=g) (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv) z 0
  simpa [g,ho,div_eq_iff (Complex.exp_ne_zero _)] using hx

namespace Matching
variable (h : Matching μ ν)
include h

theorem scale (w : ℂ) : ratio μ ν (2*w) = ratio μ ν w ^ 2 := by
  let f := ratio μ ν
  let g := fun z => f (2*z) / f z ^ 2
  have hn (z : ℂ) : f z ≠ 0 := (h.local_form z).2
  have hd : Differentiable ℂ f := fun z => (h.local_form z).1.differentiableAt
  have hg : Differentiable ℂ g :=
    (hd.comp (differentiable_const _ |>.mul differentiable_id)).div (hd.pow 2)
      (fun z => pow_ne_zero _ (hn z))
  have hm (z : ℂ) : ‖g z‖ = 1 := by
    have hp := scale_zero h.harmonic z h.linear_bound
    change Real.log ‖f (2*z)‖ - 2 * Real.log ‖f z‖ + Real.log ‖f 0‖ = 0 at hp
    rw [show f 0 = 1 from h.origin,norm_one,Real.log_one,add_zero] at hp
    unfold g
    apply Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr
      (div_ne_zero (hn _) (pow_ne_zero _ (hn z))))
    rw [norm_div,norm_pow,Real.log_div (norm_ne_zero_iff.mpr (hn _))
       (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn _))),Real.log_pow,Nat.cast_ofNat]
    exact hp
  have hb : Bornology.IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hm z).le
  have hv := hg.apply_eq_apply_of_bounded hb w 0
  have ho : g 0 = 1 := by simp [g,f,h.origin]
  rw [ho] at hv
  exact (div_eq_one_iff_eq (pow_ne_zero _ (hn w))).mp hv

theorem exp_ratio (w : ℂ) : ratio μ ν w = Complex.exp (deriv (ratio μ ν) 0 * w) :=
  exponential (fun z => (h.local_form z).1.differentiableAt)
    (fun z => (h.local_form z).2) h.origin h.scale w

end Matching
end MMSE.Symm
