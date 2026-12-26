import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! A Laplace transform that stays bounded on the wrong side comes from the zero function.
The proof uses the exponential series of a double exponential. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

theorem hasSum_exp_sub_one (y : ℝ) :
    HasSum (fun k : ℕ ↦ y ^ (k + 1) / (k + 1).factorial) (exp y - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
  rw [← Real.exp_eq_exp_ℝ] at h
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simpa using h1

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g φ : α → ℝ} {B C T₀ t : ℝ}

/-- The double exponential separates the two sides of a level. -/
theorem tendsto_level (hg : Integrable g μ) (hφ : Measurable φ) (h0 : ∀ᵐ x ∂μ, φ x ≠ t) :
    Tendsto (fun T : ℝ ↦ ∫ x, (exp (-exp (T * (φ x - t))) - 1) * g x ∂μ) atTop
      (𝓝 (-∫ x in {x | t < φ x}, g x ∂μ)) := by
  have hm : MeasurableSet {x | t < φ x} := measurableSet_lt measurable_const hφ
  rw [← integral_neg, ← integral_indicator hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |g x|)
    (Eventually.of_forall fun T ↦ ?_) (Eventually.of_forall fun T ↦ Eventually.of_forall fun x ↦ ?_)
    hg.abs ?_
  · have h1 : Measurable fun x ↦ exp (-exp (T * (φ x - t))) - 1 := by fun_prop
    exact h1.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : exp (-exp (T * (φ x - t))) ≤ 1 := by
      rw [exp_le_one_iff]; linarith [exp_pos (T * (φ x - t))]
    have h2 := exp_pos (-exp (T * (φ x - t)))
    have h3 : |exp (-exp (T * (φ x - t))) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_left (abs_nonneg _) h3
  · filter_upwards [h0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 : x ∉ {x | t < φ x} := fun h2 ↦ lt_asymm h h2
      rw [indicator_of_notMem h1]
      have h2 : Tendsto (fun T : ℝ ↦ exp (T * (φ x - t))) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr h))
      have h3 := ((((continuous_exp.tendsto _).comp h2.neg).sub_const 1).mul_const (g x))
      simpa [Function.comp_def] using h3
    · rw [indicator_of_mem (show x ∈ {x | t < φ x} from h)]
      have h2 : Tendsto (fun T : ℝ ↦ exp (T * (φ x - t))) atTop atTop :=
        tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr h))
      have h3 := (((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)).sub_const 1).mul_const
        (g x))
      simpa [Function.comp_def] using h3

/-- The same integral is small when the Laplace transform is bounded. -/
theorem abs_level_le (hg : Integrable g μ) (hφ : Measurable φ) (hB : ∀ᵐ x ∂μ, φ x ≤ B)
    (h : ∀ T, T₀ ≤ T → |∫ x, exp (T * φ x) * g x ∂μ| ≤ C) {T : ℝ} (hT : T₀ ≤ T) (hT0 : 0 ≤ T) :
    |∫ x, (exp (-exp (T * (φ x - t))) - 1) * g x ∂μ| ≤ C * (exp (exp (-(T * t))) - 1) := by
  set F : ℕ → α → ℝ := fun k x ↦ (-exp (T * (φ x - t))) ^ (k + 1) / (k + 1).factorial * g x with hF
  have e (k : ℕ) (x : α) : F k x = (-1) ^ (k + 1) * (exp (-(T * t)) ^ (k + 1) / (k + 1).factorial) *
      (exp ((k + 1) * T * φ x) * g x) := by
    have h1 : (-exp (T * (φ x - t))) ^ (k + 1) =
        (-1) ^ (k + 1) * exp (-(T * t)) ^ (k + 1) * exp ((k + 1) * T * φ x) := by
      rw [neg_pow, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    simp only [hF]
    rw [h1]
    ring
  have hb (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ exp (T * (B - t)) ^ (k + 1) / (k + 1).factorial * |g x| := by
    filter_upwards [hB] with x hx
    simp only [hF]
    rw [norm_mul, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_natCast, Real.norm_eq_abs]
    gcongr
  have hi (k : ℕ) : Integrable (F k) μ := by
    refine Integrable.mono' (hg.abs.const_mul (exp (T * (B - t)) ^ (k + 1) / (k + 1).factorial)) ?_
      (hb k)
    have h1 : Measurable fun x ↦ (-exp (T * (φ x - t))) ^ (k + 1) / (k + 1).factorial := by fun_prop
    exact h1.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hs : Summable fun k ↦ ∫ x, ‖F k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hasSum_exp_sub_one (exp (T * (B - t)))).summable.mul_right (∫ x, |g x| ∂μ))
    rw [← integral_const_mul]
    exact integral_mono_ae (hi k).norm (hg.abs.const_mul _) (hb k)
  have h1 := integral_tsum_of_summable_integral_norm hi hs
  have h2 (x : α) : ∑' k, F k x = (exp (-exp (T * (φ x - t))) - 1) * g x :=
    ((hasSum_exp_sub_one _).mul_right (g x)).tsum_eq
  simp only [h2] at h1
  rw [← h1, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded ((hasSum_exp_sub_one (exp (-(T * t)))).mul_left C) fun k ↦ ?_
  have h3 := h ((k + 1) * T) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hT0])
  simp only [e]
  rw [integral_const_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Laplace lemma.** If the exponential integrals of `g` stay bounded, then `g` has integral
zero over every set where the exponent is above a positive level. -/
theorem integral_level_eq_zero (hg : Integrable g μ) (hφ : Measurable φ) (hB : ∀ᵐ x ∂μ, φ x ≤ B)
    (h : ∀ T, T₀ ≤ T → |∫ x, exp (T * φ x) * g x ∂μ| ≤ C) (ht : 0 < t)
    (h0 : ∀ᵐ x ∂μ, φ x ≠ t) : ∫ x in {x | t < φ x}, g x ∂μ = 0 := by
  have h1 := tendsto_level hg hφ h0
  have h2 : Tendsto (fun T : ℝ ↦ C * (exp (exp (-(T * t))) - 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun T : ℝ ↦ exp (-(T * t))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ht))
    have h4 := (((continuous_exp.tendsto _).comp h3).sub_const 1).const_mul C
    simpa [Function.comp_def] using h4
  have h3 : Tendsto (fun T : ℝ ↦ ∫ x, (exp (-exp (T * (φ x - t))) - 1) * g x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 0] with T hT hT0
    exact abs_level_le hg hφ hB h hT hT0
  exact neg_eq_zero.mp (tendsto_nhds_unique h1 h3)

/-- A function whose integrals to the right of every point of an interval vanish is zero there. -/
theorem ae_zero_of_tails {g : ℝ → ℝ} (hg : Integrable g) {a : ℝ}
    (h : ∀ s, a < s → ∫ x in Ioi s, g x = 0) : ∀ᵐ x, a < x → g x = 0 := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x hx hax
  have h1 := hx x
  have h2 : (fun y ↦ ∫ s in x..y, g s) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds hax] with y hy
    have h3 := intervalIntegral.integral_interval_add_Ioi (a := x) (b := y) hg.integrableOn
      hg.integrableOn
    rwa [h x hax, h y hy, add_zero] at h3
  exact h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)

end MMSE.Two
