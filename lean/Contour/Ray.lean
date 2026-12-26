import Contour.Period
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w t a : ℂ}

open Low

/-! # Comparison on the complex ray through the zero -/

def ray (w : ℂ) (r : ℝ) := w/(r:ℂ)

lemma ray_limit (w : ℂ) : Tendsto (ray w) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero,
    ray, div_eq_mul_inv] using
    (((Complex.continuous_ofReal.tendsto _).comp
       (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul w)

lemma ray_punctured (hw : w ≠ 0) : Tendsto (ray w) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨ray_limit w, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact div_ne_zero hw (Complex.ofReal_ne_zero.mpr hr.ne')

lemma ray_expo {f : ℝ → ℂ} {c : ℂ} (hf : Tendsto f atTop (𝓝 c))
    (hc : c.re < 0) (k : ℕ) :
    Tendsto (fun r : ℝ => (r:ℂ)^k * Complex.exp (f r * r)) atTop (𝓝 0) := by
  obtain ⟨q,hq,h0⟩ := exists_between hc
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    k (-q) (neg_pos.mpr h0))
  have hh : Tendsto (fun r => (f r).re) atTop (𝓝 c.re) :=
    (Complex.continuous_re.tendsto _).comp hf
  filter_upwards [hh.eventually (gt_mem_nhds hq),eventually_gt_atTop 0] with r hr hr'
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr'.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_neg,
    Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hr) hr'.le))
    (pow_nonneg hr'.le _)

lemma ratio_formula (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (x y : ℂ) :
    gauss ((ray w r)^2) (w+ray w r*y) / gauss ((ray w r)^2) (w+ray w r*x) =
      Complex.exp ((x-y)*r) * Complex.exp ((x^2-y^2)/2) := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold gauss ray
  rw [← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  field_simp
  ring

lemma ratio_negligible (hw : w ≠ 0) {x y : ℂ → ℂ} {a b : ℂ}
    (hx : Tendsto x (𝓝 0) (𝓝 a)) (hy : Tendsto y (𝓝 0) (𝓝 b))
    (hab : a.re < b.re) (k : ℕ) :
    Tendsto (fun r : ℝ => (r:ℂ)^k *
      (gauss ((ray w r)^2) (w+ray w r*y (ray w r)) /
       gauss ((ray w r)^2) (w+ray w r*x (ray w r)))) atTop (𝓝 0) := by
  have hx' := hx.comp (ray_limit w)
  have hy' := hy.comp (ray_limit w)
  have he := ray_expo (hx'.sub hy') (by rw [Complex.sub_re]; linarith) k
  have hg := (((hx'.pow 2).sub (hy'.pow 2)).div_const 2).cexp
  have hp := he.mul hg
  rw [zero_mul] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [ratio_formula hw hr, Function.comp_apply, mul_assoc]

end MMSE.Symm
