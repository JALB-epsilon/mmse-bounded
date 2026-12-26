import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The sine functions on `[-1, 1]`: Parseval's identity and the spectral gap. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

theorem cint_mul (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x := intervalIntegral.integral_const_mul c f

theorem cint_add {f g : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, (f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add hf hg

theorem cint_split {f : ℝ → ℂ} {a b c : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable f volume b c) :
    ∫ x in a..c, f x = (∫ x in a..b, f x) + ∫ x in b..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals hf hg).symm

theorem cint_neg (f : ℝ → ℂ) (a b : ℝ) : ∫ x in a..b, -f x = -∫ x in a..b, f x :=
  intervalIntegral.integral_neg

theorem cint_parts {f g f' g' : ℝ → ℂ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hf' : Continuous f') (hg' : Continuous g') :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hf x) (fun x _ ↦ hg x)
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)

theorem cint_real (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, (f x : ℂ) = ((∫ x in a..b, f x : ℝ) : ℂ) := intervalIntegral.integral_ofReal

theorem coeffOn_eq {a b : ℝ} (f : ℝ → ℂ) (n : ℤ) (hab : a < b) :
    fourierCoeffOn hab f n = ((1 / (b - a) : ℝ) : ℂ) *
      ∫ x in a..b, (fourier (-n) (x : AddCircle (b - a)) : ℂ) * f x :=
  (fourierCoeffOn_eq_integral f n hab).trans Complex.real_smul

/-- The angle on `[-1, 1]`. -/
def angle (x : ℝ) : ℝ := π * (x + 1) / 2

/-- The sine functions that vanish at both ends. -/
def mode (k : ℕ) (x : ℝ) : ℝ := sin (k * angle x)

/-- The frequency of a mode. -/
def freq (k : ℕ) : ℝ := k * π / 2

/-- The component of a function along a mode. -/
def coef (u : ℝ → ℂ) (k : ℕ) : ℂ := ∫ x in (-1 : ℝ)..1, (mode k x : ℂ) * u x

theorem continuous_mode (k : ℕ) : Continuous (mode k) := by unfold mode angle; fun_prop

/-- Extension to `[-2, 2]` with the origin at the left end. -/
def ext (ε : ℂ) (u : ℝ → ℂ) (s : ℝ) : ℂ := if 0 ≤ s then u (s - 1) else ε * u (-s - 1)

variable {u u' : ℝ → ℂ} {ε : ℂ}

theorem ext_right (F : ℝ → ℂ → ℂ) :
    ∫ s in (0 : ℝ)..2, F s (ext ε u s) = ∫ x in (-1 : ℝ)..1, F (x + 1) (u x) := by
  have h1 : ∫ s in (0 : ℝ)..2, F s (ext ε u s) =
      ∫ s in (0 : ℝ)..2, (fun x ↦ F (x + 1) (u x)) (s - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    simp only [ext, if_pos hs.1, sub_add_cancel]
  have h2 := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2)
    (fun x ↦ F (x + 1) (u x)) (1 : ℝ)
  rw [show (0 : ℝ) - 1 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at h2
  exact h1.trans h2

theorem ext_left (F : ℝ → ℂ → ℂ) :
    ∫ s in (-2 : ℝ)..0, F s (ext ε u s) = ∫ x in (-1 : ℝ)..1, F (-(x + 1)) (ε * u x) := by
  have h1 : ∫ s in (-2 : ℝ)..0, F s (ext ε u s) =
      ∫ s in (-2 : ℝ)..0, (fun x ↦ F (-(x + 1)) (ε * u x)) (-1 - s) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h2 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h2] with s hs hs'
    rw [uIoc_of_le (by norm_num)] at hs'
    have h3 : ¬ 0 ≤ s := not_le.mpr (lt_of_le_of_ne hs'.2 hs)
    simp only [ext, if_neg h3]
    congr 1
    · ring
    · congr 2; ring
  have h2 := intervalIntegral.integral_comp_sub_left (a := -2) (b := 0)
    (fun x ↦ F (-(x + 1)) (ε * u x)) (-1 : ℝ)
  rw [show (-1 : ℝ) - 0 = -1 by norm_num, show (-1 : ℝ) - -2 = 1 by norm_num] at h2
  exact h1.trans h2

theorem measurable_ext (hu : Continuous u) : Measurable (ext ε u) :=
  Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

theorem bound_ext (hu : Continuous u) : ∃ M, ∀ s ∈ Icc (-2 : ℝ) 2, ‖ext ε u s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hu.continuousOn
  refine ⟨max M (‖ε‖ * M), fun s hs ↦ ?_⟩
  unfold ext
  split_ifs with h
  · exact (hM _ ⟨by linarith, by linarith [hs.2]⟩).trans (le_max_left _ _)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hM _ ⟨by linarith, by linarith [hs.1]⟩)
      (norm_nonneg _)).trans (le_max_right _ _)

theorem memLp_ext (hu : Continuous u) : MemLp (ext ε u) 2 (volume.restrict (Ioc (-2 : ℝ) 2)) := by
  obtain ⟨M, hM⟩ := bound_ext (ε := ε) hu
  refine MemLp.of_bound (measurable_ext hu).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hM s (Ioc_subset_Icc_self hs)

theorem interval_ext (hu : Continuous u) {q : ℝ → ℂ} (hq : Continuous q) {a b : ℝ}
    (hab : a ≤ b) (h : Icc a b ⊆ Icc (-2) 2) :
    IntervalIntegrable (fun s ↦ q s * ext ε u s) volume a b := by
  obtain ⟨M, hM⟩ := bound_ext (ε := ε) hu
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hq.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound (hq.measurable.mul (measurable_ext hu)).aestronglyMeasurable (Q * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h1 := Ioc_subset_Icc_self hs
  rw [norm_mul]
  exact mul_le_mul (hQ s h1) (hM s (h h1)) (norm_nonneg _) ((norm_nonneg _).trans (hQ s h1))

/-- The Fourier coefficients of the extension. -/
theorem coeff_ext (hu : Continuous u) (n : ℤ) :
    fourierCoeffOn (show (-2 : ℝ) < 2 by norm_num) (ext ε u) n =
      1 / 4 * ∫ x in (-1 : ℝ)..1, (Complex.exp (-((n * angle x : ℝ) * Complex.I)) +
        ε * Complex.exp ((n * angle x : ℝ) * Complex.I)) * u x := by
  rw [coeffOn_eq]
  have h1 (s : ℝ) : (fourier (-n) (s : AddCircle ((2 : ℝ) - -2)) : ℂ) * ext ε u s =
      Complex.exp (-((n * (π * s / 2) : ℝ) * Complex.I)) * ext ε u s := by
    rw [fourier_coe_apply]
    congr 2
    push_cast
    ring
  simp only [h1]
  have hq : Continuous fun s : ℝ ↦ Complex.exp (-((n * (π * s / 2) : ℝ) * Complex.I)) := by fun_prop
  rw [cint_split (b := 0) (interval_ext (ε := ε) hu hq (by norm_num) (Icc_subset_Icc le_rfl (by norm_num)))
    (interval_ext (ε := ε) hu hq (by norm_num) (Icc_subset_Icc (by norm_num) le_rfl)),
    ext_left fun s v ↦ Complex.exp (-((n * (π * s / 2) : ℝ) * Complex.I)) * v,
    ext_right fun s v ↦ Complex.exp (-((n * (π * s / 2) : ℝ) * Complex.I)) * v,
    ← cint_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1
  · norm_num
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have e1 : (-((n * (π * -(x + 1) / 2) : ℝ) * Complex.I) : ℂ) = (n * angle x : ℝ) * Complex.I := by
      rw [angle]; push_cast; ring
    have e2 : (π * (x + 1) / 2 : ℝ) = angle x := rfl
    rw [e1, e2]
    ring

/-- The size of the extension. -/
theorem norm_ext (hu : Continuous u) (hε : ‖ε‖ = 1) :
    ∫ s in (-2 : ℝ)..2, ‖ext ε u s‖ ^ 2 = 2 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := bound_ext (ε := ε) hu
  have hi {a b : ℝ} (hab : a ≤ b) (h : Icc a b ⊆ Icc (-2) 2) :
      IntervalIntegrable (fun s ↦ ((‖ext ε u s‖ ^ 2 : ℝ) : ℂ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound (by
      have := measurable_ext (ε := ε) hu; fun_prop) (M ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM s (h (Ioc_subset_Icc_self hs))) 2
  have h1 : ((∫ s in (-2 : ℝ)..2, ‖ext ε u s‖ ^ 2 : ℝ) : ℂ) =
      ((2 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← cint_real, cint_split (b := 0)
      (hi (by norm_num) (Icc_subset_Icc le_rfl (by norm_num)))
      (hi (by norm_num) (Icc_subset_Icc (by norm_num) le_rfl)),
      ext_left fun _ v ↦ ((‖v‖ ^ 2 : ℝ) : ℂ), ext_right fun _ v ↦ ((‖v‖ ^ 2 : ℝ) : ℂ)]
    simp only [norm_mul, hε, one_mul]
    rw [cint_real]
    push_cast
    ring
  exact_mod_cast h1

/-- Parseval's identity for the extension. -/
theorem parseval_ext (hu : Continuous u) (hε : ‖ε‖ = 1) :
    HasSum (fun n : ℤ ↦ ‖∫ x in (-1 : ℝ)..1, (Complex.exp (-((n * angle x : ℝ) * Complex.I)) +
      ε * Complex.exp ((n * angle x : ℝ) * Complex.I)) * u x‖ ^ 2)
      (8 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) := by
  have h1 := (hasSum_sq_fourierCoeffOn (show (-2 : ℝ) < 2 by norm_num)
    (memLp_ext (ε := ε) hu)).mul_left 16
  rw [norm_ext hu hε, smul_eq_mul] at h1
  simp only [coeff_ext hu, norm_mul, mul_pow] at h1
  have e : (16 : ℝ) * ((2 - -2)⁻¹ * (2 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2)) =
      8 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 := by ring
  rw [e] at h1
  refine h1.congr_fun fun n ↦ ?_
  norm_num
  ring

/-- A sum over the integers of an even function that vanishes at zero. -/
theorem sum_of_even {f : ℤ → ℝ} {S : ℝ} (h : HasSum f S) (he : ∀ n, f (-n) = f n) (h0 : f 0 = 0) :
    HasSum (fun k : ℕ ↦ 2 * f ((k + 1 : ℕ) : ℤ)) S := by
  have h1 := h.nat_add_neg
  rw [h0, add_zero] at h1
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, h0, add_zero,
    sub_zero] at h2
  refine h2.congr_fun fun k ↦ ?_
  rw [he, two_mul]

/-- **Parseval's identity** for the sine functions. -/
theorem parseval (hu : Continuous u) :
    HasSum (fun k : ℕ ↦ ‖coef u (k + 1)‖ ^ 2) (∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) := by
  have h1 := parseval_ext (ε := -1) hu (by simp)
  have e (n : ℤ) : ∫ x in (-1 : ℝ)..1, (Complex.exp (-((n * angle x : ℝ) * Complex.I)) +
      -1 * Complex.exp ((n * angle x : ℝ) * Complex.I)) * u x =
      -2 * Complex.I * ∫ x in (-1 : ℝ)..1, (sin (n * angle x) : ℂ) * u x := by
    rw [← cint_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    ring
  simp only [e, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, mul_pow] at h1
  have h2 := (sum_of_even h1 (fun n ↦ by
    congr 2
    have : ∫ x in (-1 : ℝ)..1, (sin ((-n : ℤ) * angle x) : ℂ) * u x =
        -∫ x in (-1 : ℝ)..1, (sin (n * angle x) : ℂ) * u x := by
      rw [← cint_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only
      rw [Int.cast_neg, neg_mul, Real.sin_neg]
      push_cast
      ring
    rw [this, norm_neg]) (by simp)).mul_left (1 / 8)
  have e2 : 1 / 8 * (8 * ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) = ∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2 := by ring
  rw [e2] at h2
  refine h2.congr_fun fun k ↦ ?_
  have e3 : coef u (k + 1) = ∫ x in (-1 : ℝ)..1, (sin (((k + 1 : ℕ) : ℤ) * angle x) : ℂ) * u x := by
    simp only [coef, mode, Int.cast_natCast]
  rw [e3]
  ring

/-- The cosine components of the derivative. -/
theorem coef_deriv (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (h1 : u 1 = 0)
    (h2 : u (-1) = 0) (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (cos (k * angle x) : ℂ) * u' x = freq k * coef u k := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ (cos (k * angle x) : ℂ)) (-(freq k * mode k x : ℝ) : ℂ) x := by
    have h3 : HasDerivAt (fun x : ℝ ↦ k * angle x) (freq k) x := by
      have h4 := ((((hasDerivAt_id x).add_const 1).const_mul π).div_const 2).const_mul (k : ℝ)
      refine h4.congr_deriv ?_
      rw [freq]; ring
    have h5 := ((Real.hasDerivAt_cos (k * angle x)).comp x h3).ofReal_comp
    refine h5.congr_deriv ?_
    rw [mode]; push_cast; ring
  have h3 := cint_parts (a := -1) (b := 1) hd hu (by have := continuous_mode k; fun_prop) hu'
  rw [h3, h1, h2, mul_zero, mul_zero, sub_zero, zero_sub, ← cint_neg, coef, ← cint_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  push_cast
  ring

/-- Bessel's inequality for the derivative. -/
theorem bessel_deriv (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (h1 : u 1 = 0)
    (h2 : u (-1) = 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, freq (k + 1) ^ 2 * ‖coef u (k + 1)‖ ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, ‖u' x‖ ^ 2 := by
  have h3 := parseval_ext (ε := 1) hu' (by simp)
  have e (n : ℤ) : ∫ x in (-1 : ℝ)..1, (Complex.exp (-((n * angle x : ℝ) * Complex.I)) +
      1 * Complex.exp ((n * angle x : ℝ) * Complex.I)) * u' x =
      2 * ∫ x in (-1 : ℝ)..1, (cos (n * angle x) : ℂ) * u' x := by
    rw [← cint_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos]
    ring
  simp only [e, norm_mul, Complex.norm_ofNat, mul_pow] at h3
  have hneg (n : ℤ) : ‖∫ x in (-1 : ℝ)..1, (cos ((-n : ℤ) * angle x) : ℂ) * u' x‖ =
      ‖∫ x in (-1 : ℝ)..1, (cos (n * angle x) : ℂ) * u' x‖ := by
    simp only [Int.cast_neg, neg_mul, Real.cos_neg]
  have h4 := h3.nat_add_neg
  simp only [hneg] at h4
  have h5 := (hasSum_nat_add_iff' 1).mpr h4
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h5
  have h6 := sum_le_hasSum (Finset.range N) (fun k _ ↦ by positivity) h5
  have h7 (k : ℕ) : freq (k + 1) ^ 2 * ‖coef u (k + 1)‖ ^ 2 =
      ‖∫ x in (-1 : ℝ)..1, (cos (((k + 1 : ℕ) : ℤ) * angle x) : ℂ) * u' x‖ ^ 2 := by
    have := coef_deriv hu hu' h1 h2 (k + 1)
    rw [Int.cast_natCast, this, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [h7]
  have h8 : 0 ≤ ‖∫ x in (-1 : ℝ)..1, (cos (((0 : ℤ) : ℝ) * angle x) : ℂ) * u' x‖ ^ 2 := by positivity
  have h9 : ∑ k ∈ Finset.range N,
      (2 ^ 2 * ‖∫ x in (-1 : ℝ)..1, (cos (((k + 1 : ℕ) : ℤ) * angle x) : ℂ) * u' x‖ ^ 2 +
        2 ^ 2 * ‖∫ x in (-1 : ℝ)..1, (cos (((k + 1 : ℕ) : ℤ) * angle x) : ℂ) * u' x‖ ^ 2) =
      8 * ∑ k ∈ Finset.range N,
        ‖∫ x in (-1 : ℝ)..1, (cos (((k + 1 : ℕ) : ℤ) * angle x) : ℂ) * u' x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h9] at h6
  linarith

theorem hasSum_le_of_sum_range_le' {f : ℕ → ℝ} {S B : ℝ} (h : HasSum f S)
    (hB : ∀ N, ∑ i ∈ Finset.range N, f i ≤ B) : S ≤ B :=
  le_of_tendsto' h.tendsto_sum_nat hB

/-- **The spectral gap.** The energy is bounded below by the low modes and by the next frequency
times the rest. -/
theorem gap (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') (h1 : u 1 = 0)
    (h2 : u (-1) = 0) (j : ℕ) :
    ∑ k ∈ Finset.range j, freq (k + 1) ^ 2 * ‖coef u (k + 1)‖ ^ 2 +
      freq (j + 1) ^ 2 * ((∫ x in (-1 : ℝ)..1, ‖u x‖ ^ 2) -
        ∑ k ∈ Finset.range j, ‖coef u (k + 1)‖ ^ 2) ≤ ∫ x in (-1 : ℝ)..1, ‖u' x‖ ^ 2 := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have h3 := ((hasSum_nat_add_iff' j).mpr (parseval hc)).mul_left (freq (j + 1) ^ 2)
  have h4 := hasSum_le_of_sum_range_le' h3 (B := (∫ x in (-1 : ℝ)..1, ‖u' x‖ ^ 2) -
    ∑ k ∈ Finset.range j, freq (k + 1) ^ 2 * ‖coef u (k + 1)‖ ^ 2) fun N ↦ ?_
  · linarith
  have h5 := bessel_deriv hu hu' h1 h2 (j + N)
  rw [Finset.sum_range_add] at h5
  have h6 : ∑ i ∈ Finset.range N, freq (j + 1) ^ 2 * ‖coef u (i + j + 1)‖ ^ 2 ≤
      ∑ i ∈ Finset.range N, freq (j + i + 1) ^ 2 * ‖coef u (j + i + 1)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [add_comm i j]
    have h7 : freq (j + 1) ≤ freq (j + i + 1) := by
      unfold freq
      have : ((j + 1 : ℕ) : ℝ) ≤ ((j + i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      gcongr
    have h8 : 0 ≤ freq (j + 1) := by unfold freq; positivity
    gcongr
  linarith

end MMSE.Two
