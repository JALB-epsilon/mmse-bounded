import Contour.Multiplicity
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.CircleAverage

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Real InnerProductSpace
variable {f g : ℂ → ℂ} {R : ℝ}

/-! # A linear bound for the absolute logarithmic mean -/

lemma jensen (hf : AnalyticOnNhd ℂ f univ) (h0 : f 0 = 1) (hr : 1 ≤ R) :
    0 ≤ circleAverage (fun z => log ‖f z‖) 0 R := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have ha := hf.mono (subset_univ (closedBall (0:ℂ) |R|))
  let D := MeromorphicOn.divisor f (closedBall (0:ℂ) |R|)
  have hd : ∀ z, 0 ≤ (D z:ℝ) := fun z =>
    Int.cast_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha z)
  rw [MeromorphicOn.circleAverage_log_norm hp.ne' ha.meromorphicOn,
    (hf 0 trivial).meromorphicTrailingCoeffAt_of_ne_zero (by simp [h0]), h0,
    norm_one, log_one, add_zero]
  apply add_nonneg _ (mul_nonneg (hd 0) (log_nonneg hr))
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall (0:ℂ) |R|
  · by_cases he : z = 0
    · simp [he]
    have hle : ‖(0:ℂ)-z‖ ≤ R := by
      simpa [Metric.mem_closedBall,dist_eq_norm,abs_of_pos hp] using hz
    exact mul_nonneg (hd z) (log_nonneg (by
      rw [← div_eq_mul_inv]
      exact (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he)))).mpr hle))
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, Int.cast_zero, zero_mul]

lemma M_bound (hμ : IsCompact μ.support) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z, log ‖M μ z‖ ≤ B * ‖z‖ := by
  obtain ⟨B,hB,h⟩ := SamplingLaw.CompactLaw.radius hμ
  refine ⟨B,hB,fun z => ?_⟩
  by_cases hz : M μ z = 0
  · rw [hz, norm_zero, log_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hz)]
  have ht : ∀ᵐ x : ℝ ∂μ, ‖Complex.exp ((x:ℂ)*z)‖ ≤ Real.exp (B*‖z‖) := by
    filter_upwards [h] with x hx
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  simpa [M, moment, SamplingLaw.CompactLaw.tilt] using norm_integral_le_of_norm_le_const ht

lemma abs_mean (hf : AnalyticOnNhd ℂ f univ) (h0 : f 0 = 1) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ z, log ‖f z‖ ≤ B * ‖z‖) (hr : 1 ≤ R) :
    circleAverage (fun z => |log ‖f z‖|) 0 R ≤ 2 * B * R := by
  have hp : 0 < R := by linarith
  have hi : CircleIntegrable (fun z => log ‖f z‖) 0 R :=
    circleIntegrable_log_norm_meromorphicOn (hf.mono (subset_univ _)).meromorphicOn
  have hle : circleAverage (|fun z => log ‖f z‖| + fun z => log ‖f z‖) 0 R ≤
      circleAverage (fun _ => 2*B*R) 0 R := by
    refine circleAverage_mono (hi.abs.add hi) (circleIntegrable_const _ _ _) ?_
    intro z hz
    have he : ‖z‖ = R := by simpa [mem_sphere,abs_of_pos hp] using hz
    have hv := hb z
    rw [he] at hv
    change |log ‖f z‖| + log ‖f z‖ ≤ 2*B*R
    rw [abs_eq_max_neg, ← max_add_add_right]
    exact max_le (by linarith) (by nlinarith)
  rw [circleAverage_const, circleAverage_add hi.abs hi] at hle
  exact (le_add_of_nonneg_right (jensen hf h0 hr)).trans hle

end MMSE.Symm
