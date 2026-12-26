import Two.Growth
import Two.Three
import Two.Trans
import Two.Segment

/-! The energy of a transform on a segment that converges cannot have the exact size
`exp (κ ^ 2 T)`. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

variable {f : ℝ → ℝ} {K C T₀ : ℝ}

/-- The transform of a density on a bounded interval is entire. -/
theorem trans_differentiable (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) (hK : 0 ≤ K)
    (T : ℝ) : Differentiable ℂ (trans f T) := by
  intro z
  have hd : Dens volume f K := ⟨hK, hf, Eventually.of_forall hs⟩
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z)
    (s := Metric.ball z 1) (F := fun z (x : ℝ) ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x)
    (F' := fun z (x : ℝ) ↦ x * Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x)
    (bound := fun x ↦ K * exp (|T| * (K ^ 2 / 2) + (‖z‖ + 1) * K) * |f x|)
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun w ↦ hd.meas T w)
    (hd.integrable T z) ?_ ?_ ((hf.abs).const_mul _) ?_
  · exact this.2.differentiableAt
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.ofReal.aestronglyMeasurable
  · refine Eventually.of_forall fun x w hw ↦ ?_
    by_cases hx : K < |x|
    · simp [hs x hx]
    have hx' := not_lt.mp hx
    have h1 : ‖w‖ ≤ ‖z‖ + 1 := by
      have h2 := norm_le_norm_add_norm_sub' w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_kernel, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h3 : T * (x ^ 2 / 2) ≤ |T| * (K ^ 2 / 2) := by
      have h4 : x ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx' 2
      calc _ ≤ |T| * (x ^ 2 / 2) := mul_le_mul_of_nonneg_right (le_abs_self T) (by positivity)
        _ ≤ _ := by gcongr
    have h5 : w.re * x ≤ (‖z‖ + 1) * K := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((Complex.abs_re_le_norm w).trans h1) hx' (abs_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul hx' (exp_le_exp.mpr (add_le_add h3 h5))
      (exp_pos _).le hK) (abs_nonneg _)
  · refine Eventually.of_forall fun x w _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ ((T * (x ^ 2 / 2) : ℝ) : ℂ) + w * x) (x : ℂ) w := by
      simpa using ((hasDerivAt_id w).mul_const (x : ℂ)).const_add ((T * (x ^ 2 / 2) : ℝ) : ℂ)
    have h2 := (h1.cexp).mul_const (f x : ℂ)
    convert h2 using 1
    ring

/-- The largest point of the support. -/
theorem exists_radius (hs : ∀ x, K < |x| → f x = 0) (hK : 0 ≤ K) :
    ∃ r, 0 ≤ r ∧ (∀ᵐ x, r < |x| → f x = 0) ∧ ∀ s, 0 ≤ s → (∀ᵐ x, s < |x| → f x = 0) → r ≤ s := by
  let S : Set ℝ := {s | 0 ≤ s ∧ ∀ᵐ x, s < |x| → f x = 0}
  have hKS : K ∈ S := ⟨hK, Eventually.of_forall hs⟩
  have hbd : BddBelow S := ⟨0, fun s hs ↦ hs.1⟩
  refine ⟨sInf S, le_csInf ⟨K, hKS⟩ fun s hs ↦ hs.1, ?_, fun s h0 h1 ↦ csInf_le hbd ⟨h0, h1⟩⟩
  have h1 (n : ℕ) : ∀ᵐ x, sInf S + 1 / ((n : ℝ) + 1) < |x| → f x = 0 := by
    obtain ⟨s, hs1, hs2⟩ := exists_lt_of_csInf_lt ⟨K, hKS⟩
      (show sInf S < sInf S + 1 / ((n : ℝ) + 1) by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    filter_upwards [hs1.2] with x hx h2 using hx (hs2.trans h2)
  filter_upwards [ae_all_iff.mpr h1] with x hx h2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
  exact hx n (by linarith)

/-- The transform on a bounded set. -/
theorem norm_trans_le (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) {κ M T : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ M) : ‖trans f T z‖ ≤ exp (κ ^ 2 / 2 * T) *
      ∫ x, exp (T * ((x ^ 2 - κ ^ 2) / 2)) * (exp (M * |x|) * |f x|) := by
  have hi : Integrable fun x : ℝ ↦ exp (T * (x ^ 2 / 2) + M * |x|) * |f x| := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (f := fun x : ℝ ↦ exp (T * (x ^ 2 / 2) + M * |x|)) (by fun_prop)
    refine Integrable.mono' (hf.abs.const_mul B) ((by fun_prop : Continuous fun x : ℝ ↦
      exp (T * (x ^ 2 / 2) + M * |x|)).aestronglyMeasurable.mul hf.abs.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs |f x|, abs_abs]
    by_cases hx : K < |x|
    · simp [hs x hx]
    · exact mul_le_mul_of_nonneg_right (hB x (abs_le.mp (not_lt.mp hx))) (abs_nonneg _)
  rw [trans, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x ↦ ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_kernel, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
    have h1 : z.re * x ≤ M * |x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg _)
    linarith
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    beta_reduce
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
    congr 2
    ring

/-- **No pure energy.** -/
theorem no_pure_energy (hf : Integrable f) (hs : ∀ x, K < |x| → f x = 0) (hK : 0 < K)
    {κ α β U : ℝ} {A b : ℝ → ℝ} (hκ : 0 ≤ κ) (hA : Tendsto A atTop (𝓝 α)) (hβ : 0 < β)
    (hb : ∀ T, T₀ ≤ T → β ≤ b T ∧ b T ≤ U)
    (up : ∀ T, T₀ ≤ T → ∫ x in (-1 : ℝ)..1, ‖trans f T (point A b T x)‖ ^ 2 ≤ C * exp (κ ^ 2 * T))
    (low : ∀ T, T₀ ≤ T → exp (κ ^ 2 * T) ≤
      C * ∫ x in (-1 : ℝ)..1, ‖trans f T (point A b T x)‖ ^ 2) : False := by
  obtain ⟨r, hr0, hrf, hrm⟩ := exists_radius hs hK.le
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (hA.eventually (Metric.ball_mem_nhds α
    (show 0 < min 1 (β / 8) by positivity)))
  set S := max (max T₀ S₁) 0 with hSd
  have s1 : T₀ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have s2 : S₁ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have s3 : 0 ≤ S := le_max_right _ _
  have hAn (T : ℝ) (hT : S ≤ T) : |A T - α| < min 1 (β / 8) := by
    simpa [Real.dist_eq] using hS₁ T (s2.trans hT)
  have hU : 0 < U := hβ.trans_le ((hb T₀ le_rfl).1.trans (hb T₀ le_rfl).2)
  set M := |α| + 1 + 2 * U with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt (T : ℝ) (hT : S ≤ T) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
      ‖(A T : ℂ) + b T * ζ * Complex.I‖ ≤ M := by
    have h1 := (hAn T hT).le.trans (min_le_left _ _)
    have h2 : |A T| ≤ |α| + 1 := by
      have := abs_add_le (A T - α) α
      rw [sub_add_cancel] at this
      linarith
    have h3 := hb T (s1.trans hT)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hβ.trans_le h3.1)]
    have := mul_le_mul h3.2 hζ (norm_nonneg _) hU.le
    linarith
  have hC : 0 < C := by
    have h1 := low T₀ le_rfl
    have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, ‖trans f T₀ (point A b T₀ x)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
    by_contra! h3
    linarith [exp_pos (κ ^ 2 * T₀), mul_nonpos_of_nonpos_of_nonneg h3 h2]
  have hrκ : r ≤ κ := by
    by_contra! hlt
    set J := (∫ x, exp (M * |x|) * |f x|) + 1 with hJ
    have hJ0 : 0 < J := by
      have : 0 ≤ ∫ x, exp (M * |x|) * |f x| := integral_nonneg fun x ↦ by positivity
      linarith
    have hiM : Integrable fun x ↦ exp (M * |x|) * |f x| := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
        (f := fun x : ℝ ↦ exp (M * |x|)) (by fun_prop)
      refine Integrable.mono' (hf.abs.const_mul B) ((by fun_prop : Continuous fun x : ℝ ↦
        exp (M * |x|)).aestronglyMeasurable.mul hf.abs.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs |f x|, abs_abs]
      by_cases hx : K < |x|
      · simp [hs x hx]
      · exact mul_le_mul_of_nonneg_right (hB x (abs_le.mp (not_lt.mp hx))) (abs_nonneg _)
    -- the bound on a bounded set
    have big (T : ℝ) (hT : S ≤ T) (z : ℂ) (hz : ‖z‖ ≤ M) :
        ‖trans f T z‖ ≤ J * exp (r ^ 2 / 2 * T) := by
      refine (norm_trans_le hf hs (κ := r) hz).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      refine (integral_mono_of_nonneg (Eventually.of_forall fun x ↦ by positivity) hiM ?_).trans
        (by linarith)
      filter_upwards [hrf] with x hx
      by_cases h1 : f x = 0
      · simp [h1]
      have h2 : x ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp fun h2 ↦ h1 (hx h2)) 2
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (s3.trans hT) (by linarith)
    set σ := (2 * r ^ 2 + κ ^ 2) / 6 with hσ
    have hσ0 : 0 ≤ σ := by positivity
    have hκr : κ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hκ two_ne_zero
    have hσr : 2 * σ < r ^ 2 := by rw [hσ]; linarith
    -- a fixed point
    set y := min (β / 8) (π / (4 * K)) with hy
    have hy0 : 0 < y := by have := pi_pos; positivity
    have hyK : y * K < π / 2 := by
      have h1 : y * K ≤ π / (4 * K) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      have h2 : π / (4 * K) * K = π / 4 := by field_simp
      linarith [pi_pos]
    set L := 8 * J ^ 4 * C + 1 with hL
    have hL1 : 1 ≤ L := by
      have : 0 ≤ 8 * J ^ 4 * C := by positivity
      linarith
    have h1 := vanish_beyond (T₀ := S) (C := L) hf hs (a := α) hy0 hyK hσ0 fun T hT ↦ by
      have hb' := hb T (s1.trans hT)
      have hb0 : 0 < b T := hβ.trans_le hb'.1
      have hbC : (b T : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
      let g : ℂ → ℂ := fun ζ ↦ trans f T (A T + b T * ζ * Complex.I)
      have hg : Differentiable ℂ g := (trans_differentiable hf hs hK.le T).comp (by fun_prop)
      set ζ : ℂ := (α + y * Complex.I - A T) / (b T * Complex.I) with hζ
      have hback : (A T : ℂ) + b T * ζ * Complex.I = α + y * Complex.I := by
        rw [hζ]
        field_simp [Complex.I_ne_zero]
        ring
      have hζn : ‖ζ‖ ≤ 1 / 4 := by
        rw [hζ, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hb0, div_le_iff₀ hb0]
        have e : (α : ℂ) + y * Complex.I - A T = ((α - A T : ℝ) : ℂ) + y * Complex.I := by
          push_cast; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0, abs_sub_comm]
        have h2 := (hAn T hT).le.trans (min_le_right _ _)
        have h3 : y ≤ β / 8 := min_le_left _ _
        linarith
      have h2 := disc_of_energy hg (M := J * exp (r ^ 2 / 2 * T)) (by positivity)
        (fun ζ hζ ↦ big T hT _ (hpt T hT ζ hζ)) hζn
      have h3 : ∫ x in (-1 : ℝ)..1, ‖g x‖ ^ 2 ≤ C * exp (κ ^ 2 * T) := up T (s1.trans hT)
      change ‖trans f T (A T + b T * ζ * Complex.I)‖ ^ 6 ≤ _ at h2
      rw [hback] at h2
      refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
      calc _ ≤ 8 * (J * exp (r ^ 2 / 2 * T)) ^ 4 * (C * exp (κ ^ 2 * T)) := h2.trans (by gcongr)
        _ = 8 * J ^ 4 * C * (exp (r ^ 2 / 2 * T) ^ 4 * exp (κ ^ 2 * T)) := by ring
        _ = 8 * J ^ 4 * C * exp (σ * T) ^ 6 := by
            rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
            congr 2
            rw [hσ]; push_cast; ring
        _ ≤ L ^ 6 * exp (σ * T) ^ 6 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc _ ≤ L := by linarith
              _ ≤ L ^ 6 := le_self_pow₀ hL1 (by norm_num)
        _ = _ := by ring
    have h2 := hrm √(2 * σ) (sqrt_nonneg _) (by
      filter_upwards [h1] with x hx h3
      refine hx ?_
      rw [← sq_abs]
      exact lt_sq_of_sqrt_lt h3)
    have h3 : √(2 * σ) < r := by
      rw [← sqrt_sq hr0]
      exact sqrt_lt_sqrt (by positivity) hσr
    linarith
  -- now the transform is too small
  have hκf : ∀ᵐ x, κ < |x| → f x = 0 := by
    filter_upwards [hrf] with x hx h1 using hx (hrκ.trans_lt h1)
  have h1 := trans_isLittle hf hs hκ hM0 hκf
  set q : ℝ → ℝ := fun T ↦ ∫ x, exp (T * ((x ^ 2 - κ ^ 2) / 2)) * (exp (M * |x|) * |f x|) with hq
  have h2 : Tendsto (fun T ↦ C * (2 * q T ^ 2)) atTop (𝓝 0) := by
    simpa using ((h1.pow 2).const_mul 2).const_mul C
  obtain ⟨T, hT1, hT2⟩ := ((h2.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop S)).exists
  have h3 : ∫ x in (-1 : ℝ)..1, ‖trans f T (point A b T x)‖ ^ 2 ≤
      2 * (exp (κ ^ 2 / 2 * T) * q T) ^ 2 := by
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
      (f := fun x ↦ ‖trans f T (point A b T x)‖ ^ 2) (C := (exp (κ ^ 2 / 2 * T) * q T) ^ 2)
      fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) (norm_trans_le hf hs (hpt T hT2 x ?_)) 2
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2]
    have h5 := (le_abs_self _).trans h4
    have h6 : |(1 : ℝ) - -1| = 2 := by norm_num
    rw [h6] at h5
    linarith
  have h4 := (low T (s1.trans hT2)).trans (mul_le_mul_of_nonneg_left h3 hC.le)
  have h5 : C * (2 * (exp (κ ^ 2 / 2 * T) * q T) ^ 2) = C * (2 * q T ^ 2) * exp (κ ^ 2 * T) := by
    have : exp (κ ^ 2 / 2 * T) ^ 2 = exp (κ ^ 2 * T) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [← this]; ring
  rw [h5] at h4
  have h6 := mul_lt_mul_of_pos_right hT1 (exp_pos (κ ^ 2 * T))
  linarith

end MMSE.Two
