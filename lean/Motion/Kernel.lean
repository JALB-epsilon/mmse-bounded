import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Regularized logarithm and its derivative. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

/-- Regularized logarithmic derivative with value two at the origin. -/
def weight (a x : ℝ) : ℝ := 2 * a / (a + |x|)

/-- Odd primitive of the weight. -/
def kernel (a x : ℝ) : ℝ := ∫ s in 0..x, weight a s

variable {a : ℝ}

theorem weight_pos (ha : 0 < a) (x : ℝ) : 0 < weight a x := by
  unfold weight
  positivity

theorem weight_zero (ha : 0 < a) : weight a 0 = 2 := by
  simp only [weight, abs_zero, add_zero]
  field_simp

theorem continuous_weight (ha : 0 < a) : Continuous (weight a) := by
  unfold weight
  exact continuous_const.div (continuous_const.add continuous_id.abs) fun x ↦
    (add_pos_of_pos_of_nonneg ha (abs_nonneg x)).ne'

theorem kernel_deriv (ha : 0 < a) (x : ℝ) : HasDerivAt (kernel a) (weight a x) x := by
  have hc := continuous_weight ha
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem continuous_kernel (ha : 0 < a) : Continuous (kernel a) :=
  continuous_iff_continuousAt.mpr fun x ↦ (kernel_deriv ha x).continuousAt

theorem kernel_neg (a x : ℝ) : kernel a (-x) = -kernel a x := by
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := x) (weight a)
  simp only [weight, abs_neg, neg_zero] at e
  unfold kernel weight
  rw [intervalIntegral.integral_symm, ← e]

theorem kernel_pos_eq (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    kernel a x = 2 * a * log (1 + x / a) := by
  have h : kernel a x = 2 * a * log (a + x) - 2 * a * log (a + 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ 2 * a * log (a + y))
      _ ((continuous_weight ha).intervalIntegrable 0 x)
    intro t ht
    have ht0 := (uIcc_of_le hx ▸ ht : t ∈ Icc (0 : ℝ) x).1
    have h₁ := ((hasDerivAt_id' t).const_add a).log (show a + t ≠ 0 by positivity)
    simpa only [weight, abs_of_nonneg ht0, one_div, one_mul, div_eq_mul_inv] using h₁.const_mul (2 * a)
  rw [h, add_zero, show 1 + x / a = (a + x) / a by field_simp, log_div (by positivity) ha.ne', mul_sub]

theorem kernel_sub (ha : 0 < a) (x y : ℝ) :
    |kernel a x - kernel a y| ≤ 4 * a * log (1 + |x - y| / a) := by
  have hgen : ∀ z : ℝ, |kernel a z| = 2 * a * log (1 + |z| / a) := by
    intro z
    have aux : 0 ≤ 2 * a * log (1 + |z| / a) :=
      mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))
    rcases le_total 0 z with hz | hz
    · rw [kernel_pos_eq ha hz, ← abs_of_nonneg hz]
      simpa only [abs_abs] using abs_of_nonneg aux
    · rw [← abs_neg (kernel a z), ← kernel_neg, kernel_pos_eq ha (neg_nonneg.mpr hz),
          ← abs_of_nonpos hz, abs_of_nonneg aux]
  have hge : ∀ z w : ℝ, 0 ≤ w → w ≤ z →
      kernel a z - kernel a w ≤ 4 * a * log (1 + |z - w| / a) := by
    intro z w hw hwz
    have hpos := log_nonneg (show 1 ≤ 1 + |z - w| / a from le_add_of_nonneg_right (by positivity))
    have hz := hw.trans hwz
    have hcmp : (1 + z / a) / (1 + w / a) ≤ 1 + |z - w| / a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hwz)]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hwz hw]
    rw [kernel_pos_eq ha hz, kernel_pos_eq ha hw, ← mul_sub, ← log_div (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hcmp) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpos)
  have mono : Monotone (kernel a) := monotone_of_hasDerivAt_nonneg
    (kernel_deriv ha) fun z ↦ (weight_pos ha z).le
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr (mono hxy))]
  rcases le_total 0 y with hy | hy
  · exact hge _ _ hy hxy
  rcases le_total x 0 with hx | hx
  · simpa only [kernel_neg, neg_sub_neg] using hge (-y) (-x) (neg_nonneg.mpr hx) (neg_le_neg hxy)
  have hh : ∀ z : ℝ, |z| ≤ |x - y| → |kernel a z| ≤ 2 * a * log (1 + |x - y| / a) := by
    intro z hz
    rw [hgen]
    gcongr
  have hhx := hh x (by rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith)
  have hhy := hh y (by rw [abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith)
  linarith [le_abs_self (kernel a x), neg_le_abs (kernel a y)]

theorem weight_diff (ha : 0 < a) (s x y : ℝ) :
    |weight a (s - x) - weight a (s - y)| ≤
      |x - y| / (2 * a) * weight a (s - x) * weight a (s - y) := by
  have h : weight a (s - x) - weight a (s - y) =
      (|s - y| - |s - x|) / (2 * a) * weight a (s - x) * weight a (s - y) := by
    unfold weight
    field_simp
    ring
  rw [h, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * a),
    abs_of_pos (weight_pos ha _), abs_of_pos (weight_pos ha _)]
  have hg := (abs_abs_sub_abs_le_abs_sub (s - y) (s - x))
  rw [show s - y - (s - x) = x - y by ring] at hg
  have hx := weight_pos ha (s - x)
  have hy := weight_pos ha (s - y)
  gcongr

end MMSE.Motion
