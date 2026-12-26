import Two.Laplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The transform of an integrable function on a bounded interval cannot grow exactly like
`exp (κ ^ 2 T / 2)`. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

variable {f g : ℝ → ℝ} {K C T₀ σ : ℝ}

/-- Bounded exponential integrals leave only an odd function. -/
theorem even_part_zero (hg : Integrable g) (hs : ∀ x, K < |x| → g x = 0)
    (h : ∀ T, T₀ ≤ T → |∫ x, exp (T * (x ^ 2 / 2 - σ)) * g x| ≤ C) :
    ∀ᵐ x, √(2 * σ) < x → g x + g (-x) = 0 := by
  refine ae_zero_of_tails (hg.add hg.comp_neg) fun s hs' ↦ ?_
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs'.le
  have hsσ : 2 * σ < s ^ 2 := Real.lt_sq_of_sqrt_lt hs'
  have hφ : Measurable fun x : ℝ ↦ x ^ 2 / 2 - σ := by fun_prop
  have hout (x : ℝ) (hx : x ∉ Icc (-K) K) : g x = 0 := hs x (by
    by_contra h1
    exact hx (abs_le.mp (not_lt.mp h1)))
  have h1 := integral_level_eq_zero (μ := volume.restrict (Icc (-K) K)) (g := g)
    (φ := fun x ↦ x ^ 2 / 2 - σ) (B := K ^ 2 / 2 - σ) (C := C) (T₀ := T₀) (t := s ^ 2 / 2 - σ)
    hg.restrict hφ (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have : x ^ 2 ≤ K ^ 2 := sq_le_sq' hx.1 hx.2
      linarith) (fun T hT ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hout x hx, mul_zero]]
      exact h T hT) (by linarith) (by
      refine ae_restrict_of_ae ?_
      have h2 : ({s, -s} : Set ℝ).Countable := by simp
      filter_upwards [h2.ae_notMem volume] with x hx h3
      have h4 : x ^ 2 = s ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h5 | h5 <;> simp [h5] at hx)
  have hS : MeasurableSet {x : ℝ | s ^ 2 / 2 - σ < x ^ 2 / 2 - σ} :=
    measurableSet_lt measurable_const hφ
  rw [Measure.restrict_restrict hS, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero hS
    inter_subset_left fun x hx ↦ hout x fun h2 ↦ hx.2 ⟨hx.1, h2⟩] at h1
  have e : {x : ℝ | s ^ 2 / 2 - σ < x ^ 2 / 2 - σ} = Ioi s ∪ Iio (-s) := by
    ext x
    have h2 : s ^ 2 / 2 - σ < x ^ 2 / 2 - σ ↔ s ^ 2 < x ^ 2 := by constructor <;> intro <;> linarith
    rw [mem_setOf_eq, h2, sq_lt_sq, abs_of_nonneg hs0, lt_abs, mem_union, mem_Ioi, mem_Iio, lt_neg]
  rw [e, setIntegral_union (by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h2 : s < x := hx
    have h3 : x < -s := hx'
    linarith) measurableSet_Iio hg.integrableOn hg.integrableOn] at h1
  change ∫ x in Ioi s, (g x + g (-x)) = 0
  rw [integral_add hg.integrableOn hg.comp_neg.integrableOn, integral_comp_neg_Ioi,
    integral_Iic_eq_integral_Iio]
  exact h1

/-- The transform at time `T`. -/
def trans (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x

theorem norm_kernel (T : ℝ) (z : ℂ) (x : ℝ) :
    ‖Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x)‖ = exp (T * (x ^ 2 / 2) + z.re * x) := by
  rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]

theorem integrable_kernel (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) (T : ℝ) (z : ℂ) :
    Integrable fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    (f := fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x)) (by fun_prop)
  refine Integrable.mono' (hf.abs.const_mul M) ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.ofReal.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : K < |x|
    · simp [hs x hx]
    · exact mul_le_mul_of_nonneg_right (hM x (abs_le.mp (not_lt.mp hx))) (abs_nonneg _)

/-- A bound at one complex point removes the function beyond the corresponding radius. -/
theorem vanish_beyond (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) {a y : ℝ} (hy : 0 < y)
    (hyK : y * K < π / 2) (hσ : 0 ≤ σ)
    (h : ∀ T, T₀ ≤ T → ‖trans f T (a + y * Complex.I)‖ ≤ C * exp (σ * T)) :
    ∀ᵐ x, 2 * σ < x ^ 2 → f x = 0 := by
  -- a weighted function with a bounded weight
  have key (q : ℝ → ℝ) (hq : Continuous q) (hq1 : ∀ x, |q x| ≤ 1)
      (hb : ∀ T, T₀ ≤ T → |∫ x, exp (T * (x ^ 2 / 2)) * (exp (a * x) * q x * f x)| ≤
        C * exp (σ * T)) :
      ∀ᵐ x, √(2 * σ) < x → exp (a * x) * q x * f x + exp (a * -x) * q (-x) * f (-x) = 0 := by
    have hi : Integrable fun x ↦ exp (a * x) * q x * f x := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
        (f := fun x : ℝ ↦ exp (a * x) * q x) (by fun_prop)
      refine Integrable.mono' (hf.abs.const_mul M) ((by fun_prop : Continuous fun x ↦
        exp (a * x) * q x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs (f x)]
      by_cases hx : K < |x|
      · simp [hs x hx]
      · exact mul_le_mul_of_nonneg_right (hM x (abs_le.mp (not_lt.mp hx))) (abs_nonneg _)
    refine even_part_zero (T₀ := T₀) (C := C) hi (fun x hx ↦ by rw [hs x hx, mul_zero])
      fun T hT ↦ ?_
    have e : ∫ x, exp (T * (x ^ 2 / 2 - σ)) * (exp (a * x) * q x * f x) =
        exp (-(σ * T)) * ∫ x, exp (T * (x ^ 2 / 2)) * (exp (a * x) * q x * f x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_assoc (exp (-(σ * T))), ← exp_add]
      congr 2
      ring
    rw [e, abs_mul, abs_of_pos (exp_pos _)]
    calc _ ≤ exp (-(σ * T)) * (C * exp (σ * T)) := mul_le_mul_of_nonneg_left (hb T hT) (exp_pos _).le
      _ = C * (exp (-(σ * T)) * exp (σ * T)) := by ring
      _ = C := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hker (T x : ℝ) : Complex.exp ((T * (x ^ 2 / 2) : ℝ) + (a + y * Complex.I) * x) * f x =
      ((exp (T * (x ^ 2 / 2)) * (exp (a * x) * cos (y * x) * f x) : ℝ) : ℂ) +
        ((exp (T * (x ^ 2 / 2)) * (exp (a * x) * sin (y * x) * f x) : ℝ) : ℂ) * Complex.I := by
    have e1 : ((T * (x ^ 2 / 2) : ℝ) : ℂ) + (a + y * Complex.I) * x =
        ((T * (x ^ 2 / 2) : ℝ) : ℂ) + ((a * x : ℝ) : ℂ) + ((y * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I]
    push_cast
    ring
  have hre (T : ℝ) : (trans f T (a + y * Complex.I)).re =
      ∫ x, exp (T * (x ^ 2 / 2)) * (exp (a * x) * cos (y * x) * f x) := by
    have h1 := integral_re (𝕜 := ℂ) (integrable_kernel hf hs T (a + y * Complex.I))
    rw [trans]
    refine h1.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    change (Complex.exp ((T * (x ^ 2 / 2) : ℝ) + (a + y * Complex.I) * x) * f x).re = _
    rw [hker, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have him (T : ℝ) : (trans f T (a + y * Complex.I)).im =
      ∫ x, exp (T * (x ^ 2 / 2)) * (exp (a * x) * sin (y * x) * f x) := by
    have h1 := integral_im (𝕜 := ℂ) (integrable_kernel hf hs T (a + y * Complex.I))
    rw [trans]
    refine h1.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    change (Complex.exp ((T * (x ^ 2 / 2) : ℝ) + (a + y * Complex.I) * x) * f x).im = _
    rw [hker, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  have h1 := key (fun x ↦ cos (y * x)) (by fun_prop) (fun x ↦ abs_cos_le_one _) fun T hT ↦ by
    rw [← hre]; exact (Complex.abs_re_le_norm _).trans (h T hT)
  have h2 := key (fun x ↦ sin (y * x)) (by fun_prop) (fun x ↦ abs_sin_le_one _) fun T hT ↦ by
    rw [← him]; exact (Complex.abs_im_le_norm _).trans (h T hT)
  have h3 : ∀ᵐ x, √(2 * σ) < x → f x = 0 ∧ f (-x) = 0 := by
    filter_upwards [h1, h2] with x hx1 hx2 hx
    have hx0 : 0 < x := (Real.sqrt_nonneg _).trans_lt hx
    by_cases hxK : K < |x|
    · exact ⟨hs x hxK, hs (-x) (by rwa [abs_neg])⟩
    have hxK' : x ≤ K := by rw [abs_of_pos hx0] at hxK; exact not_lt.mp hxK
    have hb : y * x < π / 2 := (mul_le_mul_of_nonneg_left hxK' hy.le).trans_lt hyK
    have hp : 0 < y * x := mul_pos hy hx0
    have hc : 0 < cos (y * x) := cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
    have hsn : 0 < sin (y * x) := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
    have e1 := hx1 hx
    have e2 := hx2 hx
    simp only [mul_neg, cos_neg, sin_neg] at e1 e2
    have e3 : exp (a * x) * f x + exp (-(a * x)) * f (-x) = 0 := by
      refine (mul_eq_zero.mp (?_ : cos (y * x) * _ = 0)).resolve_left hc.ne'
      linarith
    have e4 : exp (a * x) * f x - exp (-(a * x)) * f (-x) = 0 := by
      refine (mul_eq_zero.mp (?_ : sin (y * x) * _ = 0)).resolve_left hsn.ne'
      linarith
    exact ⟨(mul_eq_zero.mp (by linarith : exp (a * x) * f x = 0)).resolve_left (exp_pos _).ne',
      (mul_eq_zero.mp (by linarith : exp (-(a * x)) * f (-x) = 0)).resolve_left (exp_pos _).ne'⟩
  have h4 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h3
  filter_upwards [h3, h4] with x hx hx' hxσ
  have h5 : √(2 * σ) < |x| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by positivity) hxσ
  rcases lt_abs.mp h5 with h6 | h6
  · exact (hx h6).1
  · simpa using (hx' h6).2

theorem norm_exp_sub_exp {u w : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖Complex.exp u - Complex.exp w‖ ≤ exp M * ‖u - w‖ := by
  refine (convex_closedBall (0 : ℂ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := Complex.exp) (fun z _ ↦ (Complex.hasDerivAt_exp z).hasDerivWithinAt) (fun z hz ↦ ?_)
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hu)
  exact (Complex.norm_exp_le_exp_norm z).trans (exp_le_exp.mpr (mem_closedBall_zero_iff.mp hz))

/-- The transform when the function vanishes beyond a radius. -/
theorem norm_trans_sub_le (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) {R M T : ℝ}
    (hR : ∀ᵐ x, R < |x| → f x = 0) (hT : 0 ≤ T) {z w : ℂ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖trans f T z - trans f T w‖ ≤
      exp (R ^ 2 / 2 * T) * (exp (M * K) * (‖z - w‖ * K)) * ∫ x, |f x| := by
  rw [trans, trans, ← integral_sub (integrable_kernel hf hs T z) (integrable_kernel hf hs T w),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.abs.const_mul _) ?_
  filter_upwards [hR] with x hx
  by_cases h0 : f x = 0
  · simp [h0]
  have hxR : |x| ≤ R := not_lt.mp fun h1 ↦ h0 (hx h1)
  have hxK : |x| ≤ K := not_lt.mp fun h1 ↦ h0 (hs x h1)
  have hxn : ‖(x : ℂ)‖ ≤ K := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Complex.exp_add, Complex.exp_add, ← mul_sub, norm_mul]
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  have h1 : ‖Complex.exp ((T * (x ^ 2 / 2) : ℝ) : ℂ)‖ ≤ exp (R ^ 2 / 2 * T) := by
    rw [Complex.norm_exp, Complex.ofReal_re]
    refine exp_le_exp.mpr ?_
    have h2 : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
    nlinarith
  have hb (u : ℂ) (hu : ‖u‖ ≤ M) : ‖u * x‖ ≤ M * K := by
    rw [norm_mul]; exact mul_le_mul hu hxn (norm_nonneg _) hM
  have h2 := norm_exp_sub_exp (hb z hz) (hb w hw)
  rw [← sub_mul, norm_mul] at h2
  refine mul_le_mul h1 (h2.trans ?_) (norm_nonneg _) (exp_pos _).le
  gcongr

/-- If the function vanishes beyond `κ`, the transform is small compared with
`exp (κ ^ 2 T / 2)`. -/
theorem trans_isLittle (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) {κ M : ℝ} (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (hR : ∀ᵐ x, κ < |x| → f x = 0) :
    Tendsto (fun T : ℝ ↦ ∫ x, exp (T * ((x ^ 2 - κ ^ 2) / 2)) * (exp (M * |x|) * |f x|)) atTop
      (𝓝 0) := by
  have h0 : ∫ _ : ℝ, (0 : ℝ) = 0 := by simp
  rw [← h0]
  have hc : Continuous fun x : ℝ ↦ exp (M * |x|) := by fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ exp (M * K) * |f x|)
    (Eventually.of_forall fun T ↦ ?_) ?_ (hf.abs.const_mul _) ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hc.aestronglyMeasurable.mul hf.abs.aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop 0] with T hT
    filter_upwards [hR] with x hx
    by_cases h1 : f x = 0
    · simp [h1]
    have hxR : |x| ≤ κ := not_lt.mp fun h2 ↦ h1 (hx h2)
    have hxK : |x| ≤ K := not_lt.mp fun h2 ↦ h1 (hs x h2)
    have h2 : x ^ 2 ≤ κ ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
    have h3 : exp (T * ((x ^ 2 - κ ^ 2) / 2)) ≤ 1 := by
      rw [exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos hT (by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 * (exp (M * K) * |f x|) := by gcongr
      _ = _ := one_mul _
  · have h2 : ({κ, -κ} : Set ℝ).Countable := by simp
    filter_upwards [hR, h2.ae_notMem volume] with x hx hx2
    by_cases h1 : f x = 0
    · simp [h1]
    have hxR : |x| ≤ κ := not_lt.mp fun h3 ↦ h1 (hx h3)
    have hne : |x| ≠ κ := fun h3 ↦ by
      rcases (abs_eq hκ).mp h3 with h4 | h4 <;> simp [h4] at hx2
    have h3 : x ^ 2 < κ ^ 2 := by
      rw [← sq_abs x]; exact pow_lt_pow_left₀ (lt_of_le_of_ne hxR hne) (abs_nonneg x) two_ne_zero
    have h4 : Tendsto (fun T : ℝ ↦ exp (T * ((x ^ 2 - κ ^ 2) / 2))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (by linarith))
    simpa using h4.mul_const (exp (M * |x|) * |f x|)

/-- **No pure growth.** The transform of an integrable function on a bounded interval cannot be
of the exact size `exp (κ ^ 2 T / 2)` along points that converge exponentially fast. -/
theorem no_pure_growth (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) (hK : 0 < K)
    {a y κ c : ℝ} {z w : ℝ → ℂ} (hy : 0 < y) (hyK : y * K < π / 2) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hz : ∀ T, T₀ ≤ T → ‖z T - (a + y * Complex.I)‖ ≤ C * exp (-(c * T)))
    (up : ∀ T, T₀ ≤ T → ‖trans f T (z T)‖ ≤ C * exp (κ ^ 2 / 2 * T))
    (hw : ∀ T, T₀ ≤ T → ‖w T‖ ≤ C)
    (low : ∀ T, T₀ ≤ T → exp (κ ^ 2 / 2 * T) ≤ C * ‖trans f T (w T)‖) : False := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hw T₀ le_rfl)
  let S : Set ℝ := {s | 0 ≤ s ∧ ∀ᵐ x, s < |x| → f x = 0}
  have hKS : K ∈ S := ⟨hK.le, Eventually.of_forall hs⟩
  have hbd : BddBelow S := ⟨0, fun s hs ↦ hs.1⟩
  set r := sInf S with hr
  have hr0 : 0 ≤ r := le_csInf ⟨K, hKS⟩ fun s hs ↦ hs.1
  have hrf : ∀ᵐ x, r < |x| → f x = 0 := by
    have h1 (n : ℕ) : ∀ᵐ x, r + 1 / ((n : ℝ) + 1) < |x| → f x = 0 := by
      obtain ⟨s, hs1, hs2⟩ := exists_lt_of_csInf_lt ⟨K, hKS⟩
        (show sInf S < r + 1 / ((n : ℝ) + 1) by
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith)
      filter_upwards [hs1.2] with x hx h2 using hx (hs2.trans h2)
    filter_upwards [ae_all_iff.mpr h1] with x hx h2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
    exact hx n (by linarith)
  have hrκ : r ≤ κ := by
    by_contra! hlt
    set σ := max (κ ^ 2 / 2) (r ^ 2 / 2 - c) with hσ
    have hσ0 : 0 ≤ σ := (by positivity : 0 ≤ κ ^ 2 / 2).trans (le_max_left _ _)
    have hσr : 2 * σ < r ^ 2 := by
      have h1 : κ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hκ two_ne_zero
      have h2 : σ < r ^ 2 / 2 := max_lt (by linarith) (by linarith)
      linarith
    set I := ∫ x, |f x| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun x ↦ abs_nonneg _
    set M := ‖(a + y * Complex.I : ℂ)‖ + C with hM
    have h1 := vanish_beyond (T₀ := max T₀ 0) (C := C + exp (M * K) * (C * K) * I) hf hs
      (a := a) hy hyK hσ0 fun T hT ↦ by
        have hT1 : T₀ ≤ T := (le_max_left _ _).trans hT
        have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
        have h2 := hz T hT1
        have h3 : exp (-(c * T)) ≤ 1 := by
          rw [exp_le_one_iff]; nlinarith
        have h4 : ‖z T‖ ≤ M := by
          have h5 := norm_le_norm_add_norm_sub' (z T) (a + y * Complex.I)
          have h6 : C * exp (-(c * T)) ≤ C := mul_le_of_le_one_right hC h3
          linarith
        have h5 := norm_trans_sub_le hf hs hrf hT0 h4
          (show ‖(a + y * Complex.I : ℂ)‖ ≤ M by linarith)
        have h6 : ‖trans f T (a + y * Complex.I)‖ ≤ ‖trans f T (z T)‖ +
            ‖trans f T (z T) - trans f T (a + y * Complex.I)‖ :=
          norm_le_norm_add_norm_sub _ _
        have h7 : exp (κ ^ 2 / 2 * T) ≤ exp (σ * T) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
        have h8 : exp (r ^ 2 / 2 * T) * exp (-(c * T)) ≤ exp (σ * T) := by
          rw [← exp_add]
          refine exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right (le_max_right (κ ^ 2 / 2) (r ^ 2 / 2 - c)) hT0
          linarith
        have h9 : exp (r ^ 2 / 2 * T) * (exp (M * K) * (‖z T - (a + y * Complex.I)‖ * K)) * I ≤
            exp (M * K) * (C * K) * I * exp (σ * T) := by
          calc _ ≤ exp (r ^ 2 / 2 * T) * (exp (M * K) * (C * exp (-(c * T)) * K)) * I := by gcongr
            _ = exp (M * K) * (C * K) * I * (exp (r ^ 2 / 2 * T) * exp (-(c * T))) := by ring
            _ ≤ _ := by gcongr
        have h10 := (up T hT1).trans (mul_le_mul_of_nonneg_left h7 hC)
        rw [add_mul]
        linarith
    have h2 : √(2 * σ) ∈ S := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      filter_upwards [h1] with x hx h3
      refine hx ?_
      rw [← sq_abs]
      exact Real.lt_sq_of_sqrt_lt h3
    have h3 : √(2 * σ) < r := by
      rw [← Real.sqrt_sq hr0]
      exact Real.sqrt_lt_sqrt (by positivity) hσr
    exact absurd (csInf_le hbd h2) (not_le.mpr h3)
  -- now the transform is too small
  have hκf : ∀ᵐ x, κ < |x| → f x = 0 := by
    filter_upwards [hrf] with x hx h1 using hx (hrκ.trans_lt h1)
  have h1 := (trans_isLittle hf hs hκ hC hκf).const_mul C
  rw [mul_zero] at h1
  obtain ⟨T, hT1, hT0, hT2⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and
    ((eventually_ge_atTop T₀).and (eventually_ge_atTop 0))).exists
  have h2 : ‖trans f T (w T)‖ ≤ exp (κ ^ 2 / 2 * T) *
      ∫ x, exp (T * ((x ^ 2 - κ ^ 2) / 2)) * (exp (C * |x|) * |f x|) := by
    rw [trans, ← integral_const_mul]
    have hi : Integrable fun x : ℝ ↦ exp (T * (x ^ 2 / 2) + C * |x|) * |f x| := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
        (f := fun x : ℝ ↦ exp (T * (x ^ 2 / 2) + C * |x|)) (by fun_prop)
      refine Integrable.mono' (hf.abs.const_mul M) ((by fun_prop : Continuous fun x : ℝ ↦
        exp (T * (x ^ 2 / 2) + C * |x|)).aestronglyMeasurable.mul hf.abs.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs |f x|, abs_abs]
      by_cases hx : K < |x|
      · simp [hs x hx]
      · exact mul_le_mul_of_nonneg_right (hM x (abs_le.mp (not_lt.mp hx))) (abs_nonneg _)
    have e (x : ℝ) : exp (κ ^ 2 / 2 * T) * (exp (T * ((x ^ 2 - κ ^ 2) / 2)) *
        (exp (C * |x|) * |f x|)) = exp (T * (x ^ 2 / 2) + C * |x|) * |f x| := by
      rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
      congr 2
      ring
    simp only [e]
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_kernel, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
    have h3 : (w T).re * x ≤ C * |x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hw T hT0)) (abs_nonneg _)
    linarith
  have h3 := (low T hT0).trans (mul_le_mul_of_nonneg_left h2 hC)
  have h4 := exp_pos (κ ^ 2 / 2 * T)
  have h5 : exp (κ ^ 2 / 2 * T) * (C * ∫ x, exp (T * ((x ^ 2 - κ ^ 2) / 2)) *
      (exp (C * |x|) * |f x|)) < exp (κ ^ 2 / 2 * T) * 1 := mul_lt_mul_of_pos_left hT1 h4
  linarith

end MMSE.Two
