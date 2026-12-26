import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Relative entropy between tilted laws on a bounded interval.

The weight at time `t` is `exp (t x ^ 2 / 2 + α t x)`. The relative entropy with
respect to time zero has derivative equal to a covariance, so it is at most a
constant times the integral of `t` times the variance at time `t`. -/

noncomputable section
open MeasureTheory Real Set Filter Topology

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {K b : ℝ} {α α' : ℝ → ℝ}

/-- The exponent of the weight. -/
def psi (α : ℝ → ℝ) (t x : ℝ) : ℝ := t * (x ^ 2 / 2) + α t * x

/-- Weighted moments. -/
def mom (μ : Measure ℝ) (α : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ := ∫ x, x ^ j * exp (psi α t x) ∂μ

theorem abs_psi_le {t x A : ℝ} (hx : |x| ≤ K) (hA : |α t| ≤ A) :
    |psi α t x| ≤ |t| * (K ^ 2 / 2) + A * K := by
  have hK : 0 ≤ K := (abs_nonneg x).trans hx
  have h2 : x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  unfold psi
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]; gcongr
  · rw [abs_mul]; exact mul_le_mul hA hx (abs_nonneg _) ((abs_nonneg _).trans hA)

theorem measurable_weight (α : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    Measurable fun x ↦ x ^ j * exp (psi α t x) := by
  unfold psi; fun_prop

theorem integrable_weight (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    Integrable (fun x ↦ x ^ j * exp (psi α t x)) μ := by
  refine Integrable.of_bound (measurable_weight α j t).aestronglyMeasurable
    (K ^ j * exp (|t| * (K ^ 2 / 2) + |α t| * K)) ?_
  filter_upwards [hK] with x hx
  have hK0 : 0 ≤ K := (abs_nonneg x).trans hx
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  gcongr
  exact (le_abs_self _).trans (abs_psi_le hx le_rfl)

theorem hasDerivAt_mom (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) (j : ℕ) {t : ℝ} (ht : b < t) :
    HasDerivAt (mom μ α j) (mom μ α (j + 2) t / 2 + α' t * mom μ α (j + 1) t) t := by
  have c1 : ContinuousAt α t := (hα t ht).continuousAt
  have c2 : ContinuousAt α' t := hα'.continuousAt (Ioi_mem_nhds ht)
  let s : Set ℝ := {y | b < y ∧ |y| < |t| + 1 ∧ |α y| < |α t| + 1 ∧ |α' y| < |α' t| + 1}
  have hs : s ∈ 𝓝 t := by
    filter_upwards [Ioi_mem_nhds ht, continuous_abs.continuousAt.eventually_lt_const
      (lt_add_one |t|), c1.abs.eventually_lt_const (lt_add_one |α t|),
      c2.abs.eventually_lt_const (lt_add_one |α' t|)] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun y x ↦ x ^ j * exp (psi α y x))
    (F' := fun y x ↦ x ^ j * (exp (psi α y x) * (x ^ 2 / 2 + α' y * x)))
    (bound := fun _ ↦ K ^ j * (exp ((|t| + 1) * (K ^ 2 / 2) + (|α t| + 1) * K) *
      (K ^ 2 / 2 + (|α' t| + 1) * K))) hs
    (Eventually.of_forall fun y ↦ (measurable_weight α j y).aestronglyMeasurable)
    (integrable_weight hK α j t) (by unfold psi; fun_prop) ?_ (integrable_const _) ?_).2
  · convert h using 1
    rw [mom, mom, ← integral_div, ← integral_const_mul, ← integral_add
      ((integrable_weight hK α (j + 2) t).div_const 2)
      ((integrable_weight hK α (j + 1) t).const_mul (α' t))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  · filter_upwards [hK] with x hx y hy
    have hK0 : 0 ≤ K := (abs_nonneg x).trans hx
    have h2 : x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    · refine (le_abs_self _).trans ((abs_psi_le hx hy.2.2.1.le).trans ?_)
      gcongr; exact hy.2.1.le
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_of_nonneg (by positivity)]; gcongr
      · rw [norm_mul]; exact mul_le_mul hy.2.2.2.le hx (abs_nonneg _) (by positivity)
  · refine Eventually.of_forall fun x y hy ↦ ?_
    have hd : HasDerivAt (fun y ↦ psi α y x) (x ^ 2 / 2 + α' y * x) y := by
      unfold psi
      simpa using ((hasDerivAt_id y).mul_const (x ^ 2 / 2)).add ((hα y hy.1).mul_const x)
    exact hd.exp.const_mul _

/-- Mean and variance of the tilted law. -/
def mean (μ : Measure ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ := mom μ α 1 t / mom μ α 0 t
def var (μ : Measure ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  mom μ α 2 t / mom μ α 0 t - mean μ α t ^ 2

/-- Relative entropy of the law at time `t` with respect to the law at time zero,
for `α 0 = 0` and a probability measure. -/
def entropy (μ : Measure ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t / 2 * mom μ α 2 t + α t * mom μ α 1 t) / mom μ α 0 t - log (mom μ α 0 t)

theorem mom_zero_pos [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) :
    0 < mom μ α 0 t := by
  have h := integrable_weight hK α 0 t
  simp only [mom, pow_zero, one_mul] at h ⊢
  exact integral_exp_pos h

/-- Integral of a polynomial of degree at most four against the weight. -/
theorem integral_poly (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    ∫ x, (∑ j ∈ Finset.range n, c j * x ^ j) * exp (psi α t x) ∂μ
      = ∑ j ∈ Finset.range n, c j * mom μ α j t := by
  simp only [Finset.sum_mul, mul_assoc, mom]
  rw [integral_finset_sum _ fun j _ ↦ (integrable_weight hK α j t).const_mul (c j)]
  simp only [integral_const_mul]

theorem abs_mean_le [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) :
    |mean μ α t| ≤ K := by
  have h0 := mom_zero_pos hK α t
  rw [mean, abs_div, abs_of_pos h0, div_le_iff₀ h0, mom, mom, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae
    (integrable_weight hK α 1 t).abs ((integrable_weight hK α 0 t).const_mul K) ?_)
  filter_upwards [hK] with x hx
  simp only [pow_one, pow_zero, one_mul, abs_mul, abs_of_pos (exp_pos _)]
  gcongr

/-- The covariance of the exponent and its time derivative is controlled by the variance. -/
theorem covariance_le [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) {t β A : ℝ} (ht : 0 ≤ t)
    (hA : |α t| ≤ A * t) (hβ : |β| ≤ A) :
    let n := fun j ↦ mom μ α j t / mom μ α 0 t
    t / 2 * (n 4 / 2 + β * n 3) + α t * (n 3 / 2 + β * n 2)
        - (t / 2 * n 2 + α t * n 1) * (n 2 / 2 + β * n 1)
      ≤ (K + A) ^ 2 * (t * var μ α t) := by
  intro n
  have h0 := mom_zero_pos hK α t
  have hm := abs_mean_le hK α t
  set m := mean μ α t with hmdef
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hβ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hm
  have hn1 : n 1 = m := rfl
  have hv : var μ α t = n 2 - m ^ 2 := rfl
  -- the main inequality before normalization
  have key : ∫ x, ((x - m) ^ 2 * ((t * ((x + m) / 2) + α t) * ((x + m) / 2 + β)))
        * exp (psi α t x) ∂μ
      ≤ ∫ x, ((K + A) ^ 2 * t * (x - m) ^ 2) * exp (psi α t x) ∂μ := by
    have hint (f : ℝ → ℝ) (hf : Continuous f) :
        Integrable (fun x ↦ f x * exp (psi α t x)) μ := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
        hf.continuousOn
      have h := integrable_weight hK α 0 t
      simp only [pow_zero, one_mul] at h
      refine h.bdd_mul (c := C) hf.aestronglyMeasurable ?_
      filter_upwards [hK] with x hx using hC x (abs_le.mp hx)
    refine integral_mono_ae (hint _ (by fun_prop)) (hint _ (by fun_prop)) ?_
    filter_upwards [hK] with x hx
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hxm : |(x + m) / 2| ≤ K := by
      rw [abs_le] at hx hm ⊢; constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]
    have e1 : |t * ((x + m) / 2) + α t| ≤ t * (K + A) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hxm ht]
    have e2 : |(x + m) / 2 + β| ≤ K + A := (abs_add_le _ _).trans (add_le_add hxm hβ)
    calc _ ≤ (x - m) ^ 2 * (t * (K + A) * (K + A)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- expansion of both sides in moments
  let c : ℕ → ℝ := fun j ↦ match j with
    | 0 => (-(t / 2 * m ^ 2) - α t * m) * (-(m ^ 2 / 2) - β * m)
    | 1 => (-(t / 2 * m ^ 2) - α t * m) * β + α t * (-(m ^ 2 / 2) - β * m)
    | 2 => (-(t / 2 * m ^ 2) - α t * m) / 2 + α t * β + t / 2 * (-(m ^ 2 / 2) - β * m)
    | 3 => α t / 2 + t / 2 * β
    | _ => t / 4
  let c' : ℕ → ℝ := fun j ↦ match j with
    | 0 => (K + A) ^ 2 * t * m ^ 2
    | 1 => -((K + A) ^ 2 * t * (2 * m))
    | _ => (K + A) ^ 2 * t
  have e1 : ∫ x, ((x - m) ^ 2 * ((t * ((x + m) / 2) + α t) * ((x + m) / 2 + β)))
        * exp (psi α t x) ∂μ = ∑ j ∈ Finset.range 5, c j * mom μ α j t := by
    rw [← integral_poly hK α t c 5]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
    ring
  have e2 : ∫ x, ((K + A) ^ 2 * t * (x - m) ^ 2) * exp (psi α t x) ∂μ
      = ∑ j ∈ Finset.range 3, c' j * mom μ α j t := by
    rw [← integral_poly hK α t c' 3]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c']
    ring
  rw [e1, e2] at key
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, c', zero_add] at key
  have hj (j : ℕ) : mom μ α j t = n j * mom μ α 0 t := (div_mul_cancel₀ _ h0.ne').symm
  rw [hj 1, hj 2, hj 3, hj 4, hn1] at key
  have hsq : 0 ≤ t * (n 2 - m ^ 2) ^ 2 / 4 := by positivity
  rw [hv, hn1]
  refine le_of_mul_le_mul_right ?_ h0
  nlinarith [mul_nonneg hsq h0.le]

/-- Growth of the relative entropy. -/
theorem entropy_le [NeZero μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hb : b < 0)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b))
    {A h : ℝ} (hh : 0 ≤ h) (hA : ∀ t ∈ Icc 0 h, |α' t| ≤ A) (h00 : α 0 = 0) :
    entropy μ α h - entropy μ α 0 ≤ (K + A) ^ 2 * ∫ t in (0 : ℝ)..h, t * var μ α t := by
  have hd (j : ℕ) {t : ℝ} (ht : b < t) := hasDerivAt_mom (μ := μ) hK hα hα' j ht
  have hpos (t : ℝ) := mom_zero_pos hK α t
  have hαt (t : ℝ) (ht : t ∈ Icc 0 h) : |α t| ≤ A * t := by
    have h1 := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := α) (f' := α')
      (C := A) (x := 0) (y := t)
      (fun x hx ↦ (hα x (hb.trans_le hx.1)).hasDerivWithinAt) hA ⟨le_rfl, hh⟩ ht
    simpa [h00, abs_of_nonneg ht.1] using h1
  let E' : ℝ → ℝ := fun t ↦
    let n := fun j ↦ mom μ α j t / mom μ α 0 t
    t / 2 * (n 4 / 2 + α' t * n 3) + α t * (n 3 / 2 + α' t * n 2)
      - (t / 2 * n 2 + α t * n 1) * (n 2 / 2 + α' t * n 1)
  have hE {t : ℝ} (ht : b < t) : HasDerivAt (entropy μ α) (E' t) t := by
    have h0 := (hpos t).ne'
    have h1 := (((((hasDerivAt_id t).div_const 2).mul (hd 2 ht)).add
      ((hα t ht).mul (hd 1 ht))).div (hd 0 ht) h0).sub ((hd 0 ht).log h0)
    convert h1 using 1
    simp only [E', id, Pi.add_apply, Pi.mul_apply]
    field_simp
    ring
  have hcont : ContinuousOn (fun t ↦ (K + A) ^ 2 * (t * var μ α t)) (Icc 0 h) := by
    intro t ht
    have hc (j : ℕ) : ContinuousAt (mom μ α j) t := (hd j (hb.trans_le ht.1)).continuousAt
    have h0 := (hpos t).ne'
    unfold var mean
    exact (continuousAt_const.mul (continuousAt_id.mul (((hc 2).div (hc 0) h0).sub
      (((hc 1).div (hc 0) h0).pow 2)))).continuousWithinAt
  have hfin := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hh
    (fun t ht ↦ (hE (hb.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hE (hb.trans_le ht.1.le)).hasDerivWithinAt)
    hcont.integrableOn_Icc
    (fun t ht ↦ covariance_le hK ht.1.le (hαt t ⟨ht.1.le, ht.2.le⟩) (hA t ⟨ht.1.le, ht.2.le⟩))
  rwa [intervalIntegral.integral_const_mul] at hfin

end MMSE.Bounded.Tilt
