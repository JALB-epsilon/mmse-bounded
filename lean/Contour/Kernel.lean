import Contour.Hermite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Polynomial
open scoped Topology
namespace MMSE.Symm

/-! # Hermite expansion with a jointly continuous remainder -/

def gen (n : ℕ) (x v : ℂ) :=
  (H n).eval (x-v) * Complex.exp (v*x - v^2/2)

@[simp] lemma gen_at_zero (n : ℕ) (x : ℂ) : gen n x 0 = (H n).eval x := by simp [gen]

lemma gen_deriv (n : ℕ) (x v : ℂ) : HasDerivAt (gen n x) (gen (n+1) x v) v := by
  have he : HasDerivAt (fun u : ℂ => u*x-u^2/2) (x-v) v := by
    convert ((hasDerivAt_id' v).mul_const x).sub (((hasDerivAt_id' v).pow 2).div_const 2)
      using 1
    simp
  have hp := ((H n).hasDerivAt (x-v)).comp v ((hasDerivAt_id' v).const_sub x)
  unfold gen
  convert hp.mul he.cexp using 1
  rw [H_eval, Function.comp_apply]
  ring

def remG : ℕ → ℂ → ℂ → ℂ
  | 0, t, x => gen 0 x t
  | n+1, t, x => (∫ s : ℝ in (0:ℝ)..1, (1-(s:ℂ))^n * gen (n+1) x (s*t)) / n.factorial

@[fun_prop] lemma gen_cont (n : ℕ) {α : Type*} [TopologicalSpace α] {f g : α → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun u => gen n (f u) (g u)) := by
  exact ((H n).continuous.comp (hf.sub hg)).mul (by fun_prop)

lemma rem_cont (n : ℕ) : Continuous (Function.uncurry (remG n)) := by
  cases n with
  | zero =>
    unfold Function.uncurry
    simp only [remG]
    fun_prop
  | succ n =>
    unfold Function.uncurry
    simp only [remG]
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop

lemma line_deriv (n : ℕ) (x t : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => gen n x (u*t)) (t * gen (n+1) x (s*t)) s := by
  rw [mul_comm t]
  simpa only [one_mul, Function.comp_def] using
    ((gen_deriv n x (s*t)).comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).mul_const t)).comp_ofReal

lemma rem_step (n : ℕ) (t x : ℂ) :
    remG n t x = (H n).eval x / n.factorial + t * remG (n+1) t x := by
  cases n with
  | zero =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
      (fun s _ => line_deriv 0 x t s) ((by fun_prop : Continuous
        (fun s : ℝ => t * gen (0+1) x (s*t))).intervalIntegrable _ _)
    have e := (intervalIntegral.integral_const_mul (μ:=volume) (a:=0) (b:=1) t
      (fun u : ℝ => gen 1 x (u*t))).symm.trans h
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, gen_at_zero] at e
    simp only [remG, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (eq_add_of_sub_eq' e.symm)
  | succ n =>
    have hu : ∀ s : ℝ, HasDerivAt (fun u : ℝ => (1-(u:ℂ))^(n+1))
        (-((n:ℂ)+1) * (1-(s:ℂ))^n) s := by
      intro s
      convert (((hasDerivAt_id' (s:ℂ)).const_sub 1).pow (n+1)).comp_ofReal using 1
      simp
      ring
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a:=0) (b:=1) (u:=fun u : ℝ => (1-(u:ℂ))^(n+1))
      (v:=fun u : ℝ => gen (n+1) x (u*t))
      (u':=fun u : ℝ => -((n:ℂ)+1)*(1-(u:ℂ))^n)
      (v':=fun u : ℝ => t*gen (n+1+1) x (u*t))
      (by fun_prop) (by fun_prop) (fun u _ => hu u) (fun u _ => line_deriv (n+1) x t u)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [Complex.ofReal_one, sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul,
      Complex.ofReal_zero, sub_zero, one_pow, one_mul, gen_at_zero,
      mul_assoc, mul_left_comm _ t, intervalIntegral.integral_const_mul] at h
    simp only [remG, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h₁ : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h₂ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have scalar (a b c : ℂ) (hr : t*b = 0 - c - -((n:ℂ)+1)*a) :
        a / n.factorial = c / (((n:ℂ)+1)*n.factorial) +
          t * (b / (((n:ℂ)+1)*n.factorial)) := by
      field_simp
      linear_combination -hr
    exact scalar _ _ _ h

@[simp] lemma rem_zero (n : ℕ) (x : ℂ) :
    remG n 0 x = (H n).eval x / n.factorial := by rw [rem_step, zero_mul, add_zero]

end MMSE.Symm
