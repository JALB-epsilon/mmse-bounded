import Contour.Kernel
import Contour.Moments

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {w t : ℂ} {k m : ℕ}

/-! # The normalized tilted moment at a zero of the transform -/

def profile (μ : Measure ℝ) (w : ℂ) (k m : ℕ) (t x : ℂ) :=
  ∫ u : ℝ, SamplingLaw.CompactLaw.tilt 0 w u * (u:ℂ)^(k+m) * remG m (t*u) x ∂μ

@[fun_prop] lemma remG_cont (m : ℕ) {α : Type*} [TopologicalSpace α] {f g : α → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => remG m (f a) (g a) :=
  (rem_cont m).comp (hf.prodMk hg)

lemma profile_cont (hμ : IsCompact μ.support) (w : ℂ) (k m : ℕ) :
    Continuous (Function.uncurry (profile μ w k m)) := by
  have hc : Continuous (fun y : (ℂ × ℂ) × ℝ =>
      SamplingLaw.CompactLaw.tilt 0 w y.2 * (y.2:ℂ)^(k+m) * remG m (y.1.1*y.2) y.1.2) := by
    unfold SamplingLaw.CompactLaw.tilt
    fun_prop
  have hi := continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun p : ℂ × ℂ => fun u : ℝ =>
      SamplingLaw.CompactLaw.tilt 0 w u * (u:ℂ)^(k+m) * remG m (p.1*u) p.2) hc hμ
  have he : μ.restrict μ.support = μ :=
    Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  simp only [he] at hi
  exact hi

lemma profile_zero (μ : Measure ℝ) (w : ℂ) (k m : ℕ) (x : ℂ) :
    profile μ w k m 0 x = moment μ (k+m) 0 w * ((H m).eval x / m.factorial) := by
  simp only [profile, moment, zero_mul, rem_zero]
  exact integral_mul_const _ _

lemma profile_step (hμ : IsCompact μ.support) (w t x : ℂ) (k m : ℕ) :
    profile μ w k m t x = moment μ (k+m) 0 w * ((H m).eval x / m.factorial) +
      t * profile μ w k (m+1) t x := by
  unfold profile moment
  erw [← integral_mul_const, ← integral_const_mul, ← integral_add (compact_int hμ ?_)
    (compact_int hμ ?_)]
  · apply integral_congr_ae
    filter_upwards with u
    rw [rem_step m, ← Nat.add_assoc, pow_succ]
    ring
  all_goals unfold SamplingLaw.CompactLaw.tilt; fun_prop

lemma profile_base (μ : Measure ℝ) (w t x : ℂ) (k : ℕ) :
    moment μ k (t^2) (w+t*x) = profile μ w k 0 t x := by
  apply integral_congr_ae
  filter_upwards with u
  simp only [SamplingLaw.CompactLaw.tilt, remG, gen, H_zero, Polynomial.eval_one, one_mul,
    Nat.add_zero]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

lemma expand (hμ : IsCompact μ.support) (k m : ℕ)
    (hv : ∀ j < m, moment μ (k+j) 0 w = 0) (t x : ℂ) :
    moment μ k (t^2) (w+t*x) = t^m * profile μ w k m t x := by
  induction m with
  | zero => rw [pow_zero, one_mul, profile_base]
  | succ m ih =>
    rw [ih (fun j hj => hv j (Nat.lt_succ_of_lt hj)), profile_step hμ w t x k m,
      hv m (Nat.lt_succ_self m), zero_mul, zero_add, pow_succ, mul_assoc]

lemma Order.expand0 (h : Order μ w m) (t x : ℂ) :
    moment μ 0 (t^2) (w+t*x) = t^m * profile μ w 0 m t x :=
  expand h.compact 0 m (fun i hi => h.low (0+i) (by omega)) t x

lemma Order.expand1 (h : Order μ w (m+1)) (t x : ℂ) :
    moment μ 1 (t^2) (w+t*x) = t^m * profile μ w 1 m t x :=
  expand h.compact 1 m (fun i hi => h.low (1+i) (by omega)) t x

lemma Order.profile_diff (h : Order μ w m) (ht : t ≠ 0) :
    Differentiable ℂ (profile μ w 0 m t) := by
  have he : profile μ w 0 m t = fun x => moment μ 0 (t^2) (w+t*x) / t^m :=
    funext fun x => by rw [h.expand0]; exact (mul_div_cancel_left₀ _ (pow_ne_zero _ ht)).symm
  rw [he]
  intro x
  apply DifferentiableAt.div_const
  exact (entire h.compact _ _ _).differentiableAt.comp x (by fun_prop)

lemma Order.profile_nonzero (h : Order μ w m) (x : ℂ) :
    profile μ w 0 m 0 x ≠ 0 ↔ x ∉ zeros m := by
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [profile_zero, mem_zeros, h.high, div_eq_zero_iff, hf]

lemma Order.slope_nonzero (h : Order μ w (m+1)) {x : ℂ} (hx : x ∈ zeros (m+1)) :
    profile μ w 1 m 0 x ≠ 0 := by
  have he := simple (mem_zeros.mp hx)
  rw [H_deriv_eval] at he
  rw [profile_zero, add_comm 1 m]
  exact mul_ne_zero h.high (div_ne_zero (right_ne_zero_of_mul he)
    (by exact_mod_cast Nat.factorial_ne_zero _))

end MMSE.Symm
