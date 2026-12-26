import Bounded.SizeLate

/-! The two-sided size of the factors, proportional to the length times the integral of the
variances. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt.Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ} {S q A : ℝ}

/-- The exponential moments of the first half. -/
theorem exp_moment (h : Balance p n K b a a') (hq : 1 ≤ q) (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A ∧ K ≤ mean p a T - mean n a T)
    {t : ℝ} (ht : |t| ≤ q) :
    ∫ x, exp (t * ((mean p a S - mean n a S) / 2 * (x - mean p a S) +
      (x - mean p a S) ^ 2 / 2)) ∂(lawAt p a S) ≤
      exp ((1 + 3 * K * (K + A) + exp (2 * K * (K + A) + K ^ 2) / 2) *
        (q * ∫ s in (S - q - 1)..(S + q), spread p n a s)) := by
  have hK := h.pos
  have ht' := abs_le.mp ht
  have := lawAt_prob h.abs_right a S
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA S ⟨by linarith, by linarith⟩).1
  have e1 := h.mean_change hS (fun T hT ↦ (hA T hT).1) ht
  have e2 := h.shift_change hq hS hA ht
  have hv : var p a (S + t) ≤ exp (2 * K * (K + A) + K ^ 2) *
      ∫ s in (S - q - 1)..(S + q), spread p n a s := by
    refine (var_le_integral (b := b) h.abs_right h.shift h.cont (by linarith) fun T hT ↦
      (hA T ⟨by linarith [hT.1], by linarith [hT.2]⟩).1).trans ?_
    exact mul_le_mul_of_nonneg_left (h.integral_part h.continuousOn_var
      (fun t ↦ le_add_of_nonneg_right (var_nonneg h.abs_left a t)) hS (by linarith)
      (by linarith) (by linarith)) (exp_pos _).le
  set I := ∫ s in (S - q - 1)..(S + q), spread p n a s with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ h.spread_nonneg t
  have b1 := abs_mean_le h.abs_right a (S + t)
  have b2 := abs_mean_le h.abs_left a S
  have hmom := mom_zero_le (lawAt_ae h.abs_right a S) (shiftAt a S) t
  rw [mean_lawAt h.abs_right, var_lawAt h.abs_right] at hmom
  have hv0 := var_nonneg h.abs_right a (S + t)
  generalize mean p a (S + t) = r at *
  generalize var p a (S + t) = w at *
  set m := mean p a S with hm
  set m' := mean n a S with hm'
  set δ := shiftAt a S t + (m + m') / 2 * t with hδ
  have hδ' : |δ| ≤ (1 / (2 * K) + (K + A)) * (q * I) := e2
  have hpt : ∀ᵐ x ∂(lawAt p a S), exp (t * ((m - m') / 2 * (x - m) + (x - m) ^ 2 / 2)) ≤
      exp (|δ| * K + t * (m * m') / 2) * exp (psi (shiftAt a S) t x) := by
    filter_upwards [lawAt_ae h.abs_right a S] with x hx
    rw [← exp_add, exp_le_exp]
    have e3 : -(δ * x) ≤ |δ| * K := by
      refine (neg_le_abs (δ * x)).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have e4 : t * ((m - m') / 2 * (x - m) + (x - m) ^ 2 / 2) =
        psi (shiftAt a S) t x - δ * x + t * (m * m') / 2 := by
      rw [hδ, psi]; ring
    linarith
  refine (integral_mono_ae (integrable_cont (lawAt_ae h.abs_right a S) (by fun_prop))
    ((integrable_cont (lawAt_ae h.abs_right a S)
      (continuous_psi _ t).rexp).const_mul _) hpt).trans ?_
  rw [integral_const_mul, ← mom_zero]
  refine (mul_le_mul_of_nonneg_left hmom (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have e5 : |δ| * K + t * (m * m') / 2 + (psi (shiftAt a S) t r + t * w / 2) =
      |δ| * K + δ * r + t * ((r - m) * (r - m')) / 2 + t * w / 2 := by
    rw [hδ, psi]; ring
  rw [e5]
  have e6 : δ * r ≤ |δ| * K := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b1 (abs_nonneg _))
  have e7 : |δ| * K ≤ (1 / 2 + K * (K + A)) * (q * I) := by
    refine (mul_le_mul_of_nonneg_right hδ' hK.le).trans (le_of_eq ?_)
    field_simp
  have e8 : t * ((r - m) * (r - m')) ≤ q * ((K + A) * I * (2 * K)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have : |r - m'| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
    exact mul_le_mul ht (mul_le_mul e1 this (abs_nonneg _) (by positivity)) (by positivity)
      (by linarith)
  have e9 : t * w ≤ q * (exp (2 * K * (K + A) + K ^ 2) * I) :=
    mul_le_mul ht'.2 hv hv0 (by linarith)
  linarith

/-- Size of the first factor. -/
theorem size_right (h : Balance p n K b a a') (hq : 1 ≤ q) (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A ∧ K ≤ mean p a T - mean n a T)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ -mean n a S / 2) {t : ℝ} {u : ℂ}
    (hu : ‖u‖ + κ * |t| ≤ κ * q) :
    ‖cfactor (lawAt p a S) 1 ((mean p a S - mean n a S) / 2) (mean p a S) t u‖ ≤
      exp (twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s)) ∧
    exp (-(twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s))) ≤
      ‖cfactor (lawAt p a S) 1 ((mean p a S - mean n a S) / 2) (mean p a S) t 0‖ := by
  have hK := h.pos
  have := lawAt_prob h.abs_right a S
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA S ⟨by linarith, by linarith⟩).1
  have htq : |t| ≤ q := by
    refine le_of_mul_le_mul_left ?_ hκ
    linarith [norm_nonneg u]
  have h0 := (mom_zero_pos h.abs_right a S).ne'
  have m1 : ∫ x, (x - mean p a S) ∂(lawAt p a S) = 0 := by
    have := integral_centered h.abs_right a S 1 0
    rw [integral_lawAt]
    simpa using this
  have m2 : ∫ x, (x - mean p a S) ^ 2 ∂(lawAt p a S) = var p a S := by
    have := integral_centered h.abs_right a S 0 1
    rw [integral_lawAt]
    simpa using this
  have hp := h.exp_moment hq hS hA (t := q) (by rw [abs_of_nonneg (by linarith)])
  have hn := h.exp_moment hq hS hA (t := -q) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have hv : var p a S ≤ exp (2 * K * (K + A) + K ^ 2) *
      ∫ s in (S - q - 1)..(S + q), spread p n a s := by
    refine (var_le_integral (b := b) h.abs_right h.shift h.cont (by linarith) fun T hT ↦
      (hA T ⟨by linarith [hT.1], by linarith [hT.2]⟩).1).trans ?_
    exact mul_le_mul_of_nonneg_left (h.integral_part h.continuousOn_var
      (fun t ↦ le_add_of_nonneg_right (var_nonneg h.abs_left a t)) hS (by linarith)
      (by linarith) (by linarith)) (exp_pos _).le
  have hv0 := var_nonneg h.abs_right a S
  set I := ∫ s in (S - q - 1)..(S + q), spread p n a s with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ h.spread_nonneg t
  have hw : |t| * var p a S ≤ q * (exp (2 * K * (K + A) + K ^ 2) * I) :=
    mul_le_mul htq hv hv0 (by linarith)
  have hE : 0 ≤ exp (2 * K * (K + A) + K ^ 2) * (q * I) := by positivity
  rw [cfactor_ofReal, cfactor_ofReal]
  constructor
  · refine (norm_factor_two_sided (lawAt_ae h.right a S) hκ ?_ m1 m2 hp hn hu).trans
      (exp_le_exp.mpr ?_)
    · linarith
    · rw [twoCost]; linarith
  · refine (exp_le_exp.mpr ?_).trans (le_factor_zero (lawAt_ae h.abs_right a S) t m1 m2)
    have : 0 ≤ (2 + 6 * K * (K + A)) * (q * I) := by positivity
    rw [twoCost]; linarith

/-- Size of the second factor, with its own orientation. -/
theorem size_left (h : Balance p n K b a a') (hq : 1 ≤ q) (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A ∧ K ≤ mean p a T - mean n a T)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ mean p a S / 2) {t : ℝ} {u : ℂ}
    (hu : ‖u‖ + κ * |t| ≤ κ * q) :
    ‖cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) S) 1 ((mean p a S - mean n a S) / 2)
      (mean (n.map Neg.neg) (fun T ↦ -a T) S) t u‖ ≤
      exp (twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s)) ∧
    exp (-(twoCost K A * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s))) ≤
      ‖cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) S) 1 ((mean p a S - mean n a S) / 2)
        (mean (n.map Neg.neg) (fun T ↦ -a T) S) t 0‖ := by
  have := neZero_neg n
  have := neZero_neg p
  have h1 := h.reflect.size_right hq hS (fun T hT ↦ ⟨by rw [abs_neg]; exact (hA T hT).1, by
    rw [mean_reflect, mean_reflect]; linarith [(hA T hT).2]⟩) hκ (by
    rw [mean_reflect, neg_neg]; exact hκ') hu
  have e1 : (mean (n.map Neg.neg) (fun T ↦ -a T) S - mean (p.map Neg.neg) (fun T ↦ -a T) S) / 2 =
      (mean p a S - mean n a S) / 2 := by rw [mean_reflect, mean_reflect]; ring
  have e2 : ∫ s in (S - q - 1)..(S + q),
      spread (n.map Neg.neg) (p.map Neg.neg) (fun T ↦ -a T) s =
      ∫ s in (S - q - 1)..(S + q), spread p n a s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp only [spread, var_reflect]; exact add_comm _ _
  rw [e1, e2] at h1
  exact h1

end MMSE.Bounded.Tilt.Balance
