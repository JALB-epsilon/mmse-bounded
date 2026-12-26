import Two.Flow

/-! Real and imaginary parts of integrals, conjugates of derivatives, and components of quotients. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two

theorem cint_re {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) a b)).symm

theorem cint_im {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im :=
  (Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) a b)).symm

theorem hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ conj (f x)) (conj f') x :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp_hasDerivAt x hf

theorem coef_quot (u : ℝ → ℂ) (M : ℂ) (k : ℕ) : coef (fun x ↦ u x / M) k = coef u k / M := by
  rw [coef, coef, div_eq_mul_inv, mul_comm, ← cint_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only
  rw [div_eq_mul_inv]; ring

theorem coef_sub {u g : ℝ → ℂ} (hu : Continuous u) (hg : Continuous g) (k : ℕ) :
    coef (fun x ↦ u x - g x) k = coef u k - coef g k := by
  have hm := continuous_mode k
  rw [coef, coef, coef, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

end MMSE.Two
