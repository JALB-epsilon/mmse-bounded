import Two.Wave
import Two.Lens
import Two.Three

/-! The same function on two segments. On each segment it is the winning mode, up to an error of the
size of the variances with a smaller real part. The comparison of two segments gives the ratio of the
two winning components up to an error that is small compared with the variances. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- A transform that vanishes at a fine zero, with its winning mode. -/
structure Won (P : Measure ℝ) (K : ℝ) (a a' : ℝ → ℝ) (l : ℕ) (z z' z'' w w' : ℝ → ℂ) (C T₀ : ℝ)
    (μ : Measure ℝ) (f : ℝ → ℝ) (K₁ : ℝ) (j : ℕ) : Prop where
  ends : Ends P K
  bal : Balance (posHalf P) (negHalf P) K 0 a a'
  slow : Slow (spread (posHalf P) (negHalf P) a)
  fine : Fine P a l z z' z'' w w' C T₀
  dens : Dens μ f K₁
  zero : ∀ T, T₀ < T → tr μ f T (z T + w T) = 0
  index : 1 ≤ j
  le : j ≤ 2 * l + 1
  size_pos : ∀ᶠ T in atTop, 0 < size (wave μ f z z' w) T
  wins : Tendsto (fun T ↦ ‖coef (wave μ f z z' w T) j‖ ^ 2 / size (wave μ f z z' w) T) atTop (𝓝 1)

/-- The transform in the frame of the law. -/
def tilted (P : Measure ℝ) (a : ℝ → ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (T : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (-(middle (posHalf P) (negHalf P) a T : ℂ) * (ζ - a T)) * tr μ f T ζ

/-- The exponent between the frame and the gauge of the segment. -/
def shiftE (P : Measure ℝ) (a : ℝ → ℝ) (z z' w : ℝ → ℂ) (T y : ℝ) : ℂ :=
  ((-(middle (posHalf P) (negHalf P) a T) * (mid z w T - a T) +
    imPart z' T / (2 * half z w T) * y ^ 2 : ℝ) : ℂ) -
    (((rePart z' T + middle (posHalf P) (negHalf P) a T) * y : ℝ) : ℂ) * Complex.I

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {l : ℕ}
  {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} {j : ℕ}

omit [IsFiniteMeasure P] in
theorem tilted_eq {T : ℝ} (hb : half z w T ≠ 0) (y : ℝ) :
    tilted P a μ f T (mid z w T + y * Complex.I) =
      Complex.exp (shiftE P a z z' w T y) * wave μ f z z' w T (y / half z w T) := by
  have hbC : (half z w T : ℂ) ≠ 0 := by exact_mod_cast hb
  have e1 : point (mid z w) (half z w) T (y / half z w T) = mid z w T + y * Complex.I := by
    rw [point]; push_cast; field_simp
  rw [tilted, wave, seg, e1, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [shiftE, gauge]
  push_cast
  field_simp
  ring

theorem height_ge (l : ℕ) : Real.pi / 2 ≤ height l := by
  rw [height]
  have h1 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have := Real.pi_pos
  push_cast
  nlinarith

omit [IsFiniteMeasure P] in
/-- The center of the half laws tends to zero. -/
theorem middle_lim (hB : Balance (posHalf P) (negHalf P) K 0 a a') :
    Tendsto (middle (posHalf P) (negHalf P) a) atTop (𝓝 0) := by
  have h1 := (hB.mean_right.add hB.mean_left).div_const 2
  rw [add_neg_cancel, zero_div] at h1
  exact h1

/-- Geometry of a fine segment, up to errors that are small compared with the variances. -/
theorem Won.geo (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, Real.pi / (8 * K) ≤ half z w T ∧ half z w T ≤ 4 * height l / K ∧
      K / 2 ≤ halfGap (posHalf P) (negHalf P) a T ∧ halfGap (posHalf P) (negHalf P) a T ≤ 2 * K ∧
      0 < spread (posHalf P) (negHalf P) a T ∧ spread (posHalf P) (negHalf P) a T ≤ η ∧
      |half z w T - height l / halfGap (posHalf P) (negHalf P) a T| ≤
        η * spread (posHalf P) (negHalf P) a T ∧
      |mid z w T - a T| ≤ (C + 1) * spread (posHalf P) (negHalf P) a T ∧
      |rePart z' T + middle (posHalf P) (negHalf P) a T| ≤ C * spread (posHalf P) (negHalf P) a T ∧
      |imPart z' T / (2 * half z w T) + spread (posHalf P) (negHalf P) a T / 4| ≤
        η * spread (posHalf P) (negHalf P) a T := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hh2 := height_ge l
  obtain ⟨S₁, hS₁, hgeo⟩ := h.fine.track.geometry h.ends h.bal
  set η₁ := min (η / 2) (min 1 (η * height l / (4 * K))) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have n1 : η₁ ≤ η / 2 := min_le_left _ _
  have n2 : η₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have n3 : η₁ ≤ η * height l / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [eventually_ge_atTop S₁, h.slow.pos, h.fine.corr_small h.slow (half_pos hη₁0),
    h.fine.height₀ (η₁ / 2) (half_pos hη₁0), h.fine.height₁ (η₁ / 2) (half_pos hη₁0),
    h.slow.lim.eventually (gt_mem_nhds hη₁0)]
    with T hT hv ⟨hw, _⟩ h0 h1 hv1
  have hT0 := hS₁.trans_le hT
  obtain ⟨k1, k2, b1, b2, -, -, -⟩ := hgeo T hT
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  set d := middle (posHalf P) (negHalf P) a T with hd
  have hk0 : 0 < k := by linarith
  have b0 : 0 < half z w T := lt_of_lt_of_le (by positivity) b1
  have g0 : |half z w T - height l / k| ≤ η₁ * v := by
    have e : half z w T - height l / k = ((z T).im - height l / k) + (w T).im := by
      rw [half, Complex.add_im]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := (Complex.abs_im_le_norm (w T)).trans hw
    linarith
  refine ⟨?_, b2, k1, k2, hv, by linarith, g0.trans (mul_le_mul_of_nonneg_right (by linarith) hv.le),
    ?_, ?_, ?_⟩
  · refine le_trans ?_ b1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have e : mid z w T - a T = (z T - (a T + (height l / k : ℝ) * Complex.I)).re + (w T).re := by
      rw [mid, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have q1 := (Complex.abs_re_le_norm _).trans (h.fine.track.near T hT0)
    have q2 := (Complex.abs_re_le_norm (w T)).trans hw
    have q3 : η₁ / 2 * v ≤ 1 * v := mul_le_mul_of_nonneg_right (by linarith) hv.le
    rw [add_mul]
    exact add_le_add q1 (q2.trans q3)
  · have q1 := (Complex.abs_re_le_norm _).trans (h.fine.track.speed T hT0)
    rwa [Complex.add_re, Complex.ofReal_re] at q1
  · have e : imPart z' T / (2 * half z w T) + v / 4 =
        (2 * (imPart z' T + height l / (2 * k) * v) + v * (half z w T - height l / k)) /
          (4 * half z w T) := by
      field_simp
      ring
    have h1' : |imPart z' T + height l / (2 * k) * v| ≤ η₁ / 2 * v := h1
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 4 * half z w T), div_le_iff₀ (by positivity)]
    have q1 : |2 * (imPart z' T + height l / (2 * k) * v) + v * (half z w T - height l / k)| ≤
        2 * (η₁ * v) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hv]
      have q2 : v * |half z w T - height l / k| ≤ 1 * (η₁ * v) :=
        mul_le_mul (hv1.le.trans n2) g0 (abs_nonneg _) zero_le_one
      linarith
    refine q1.trans ?_
    have q3 : η * v * (4 * (height l / (4 * K))) ≤ η * v * (4 * half z w T) := by gcongr
    have q4 : η * v * (4 * (height l / (4 * K))) = 4 * (η * height l / (4 * K)) * v := by ring
    have q5 := mul_le_mul_of_nonneg_right n3 hv.le
    have q6 : 0 ≤ η₁ * v := by positivity
    linarith

/-- The exponent is of the size of the variances, and its real part is explicit. -/
theorem Won.exponent (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, ∀ y : ℝ, |y| ≤ 1 / K →
      ‖shiftE P a z z' w T y‖ ≤ (K * (C + 1) + 2 / K ^ 2 + C / K) * spread (posHalf P) (negHalf P) a T ∧
      |(shiftE P a z z' w T y).re + spread (posHalf P) (negHalf P) a T / 4 * y ^ 2| ≤
        η * spread (posHalf P) (negHalf P) a T := by
  have hK := h.ends.pos
  have hC := h.fine.track.nonneg
  have lim := (middle_lim h.bal).norm
  rw [norm_zero] at lim
  filter_upwards [h.geo (show 0 < min 1 (η * K ^ 2 / 2) by positivity),
    lim.eventually (gt_mem_nhds (show 0 < η / (2 * (C + 1)) by positivity))]
    with T ⟨_, _, _, _, hv, _, _, g1, g2, g3⟩ hd y hy
  rw [Real.norm_eq_abs] at hd
  have hdK := abs_middle_le h.ends h.bal T
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set d := middle (posHalf P) (negHalf P) a T with hdd
  have hy2 : y ^ 2 ≤ 1 / K ^ 2 := by
    rw [← sq_abs, ← one_div_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have ere : (shiftE P a z z' w T y).re =
      -d * (mid z w T - a T) + imPart z' T / (2 * half z w T) * y ^ 2 := by
    rw [shiftE, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
  have r1 : |(shiftE P a z z' w T y).re + v / 4 * y ^ 2| ≤ η * v := by
    have e : (shiftE P a z z' w T y).re + v / 4 * y ^ 2 =
        -d * (mid z w T - a T) + (imPart z' T / (2 * half z w T) + v / 4) * y ^ 2 := by rw [ere]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg y)]
    have q1 : |d| * |mid z w T - a T| ≤ η / (2 * (C + 1)) * ((C + 1) * v) :=
      mul_le_mul hd.le g1 (abs_nonneg _) (by positivity)
    have q2 : |imPart z' T / (2 * half z w T) + v / 4| * y ^ 2 ≤ η * K ^ 2 / 2 * v * (1 / K ^ 2) :=
      mul_le_mul (g3.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)) hy2 (sq_nonneg y)
        (by positivity)
    have q3 : η / (2 * (C + 1)) * ((C + 1) * v) = η / 2 * v := by field_simp
    have q4 : η * K ^ 2 / 2 * v * (1 / K ^ 2) = η / 2 * v := by field_simp
    linarith
  refine ⟨?_, r1⟩
  have e : shiftE P a z z' w T y = (((-d * (mid z w T - a T) : ℝ) : ℂ) +
      (((imPart z' T / (2 * half z w T) + v / 4) * y ^ 2 - v / 4 * y ^ 2 : ℝ) : ℂ)) -
      (((rePart z' T + d) * y : ℝ) : ℂ) * Complex.I := by
    rw [shiftE]; push_cast; ring
  have q1 : |-d * (mid z w T - a T)| ≤ K * ((C + 1) * v) := by
    rw [abs_mul, abs_neg]; exact mul_le_mul hdK g1 (abs_nonneg _) hK.le
  have q2 : |(imPart z' T / (2 * half z w T) + v / 4) * y ^ 2 - v / 4 * y ^ 2| ≤ 1 / K ^ 2 * (2 * v) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos (by positivity : 0 < v / 4)]
    have s1 := g3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le)
    have s2 := mul_le_mul s1 hy2 (sq_nonneg y) (by positivity : 0 ≤ 1 * v)
    have s3 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ v / 4)
    have s4 : 0 ≤ 1 / K ^ 2 * v := by positivity
    linarith
  have q3 : |(rePart z' T + d) * y| ≤ C * v * (1 / K) := by
    rw [abs_mul]; exact mul_le_mul g2 hy (abs_nonneg _) (by positivity)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have n1 := norm_add_le ((-d * (mid z w T - a T) : ℝ) : ℂ)
    (((imPart z' T / (2 * half z w T) + v / 4) * y ^ 2 - v / 4 * y ^ 2 : ℝ) : ℂ)
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at n1
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have e2 : (K * (C + 1) + 2 / K ^ 2 + C / K) * v =
      K * ((C + 1) * v) + 1 / K ^ 2 * (2 * v) + C * v * (1 / K) := by ring
  rw [e2]
  linarith

/-- The angle of the mode at a height, up to an error that is small compared with the variances. -/
theorem Won.angle (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, ∀ y : ℝ, |y| ≤ 1 / K → |mode j (y / half z w T) -
      Real.sin (freq j / height l * halfGap (posHalf P) (negHalf P) a T * y + freq j)| ≤
        η * spread (posHalf P) (negHalf P) a T := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hf := freq_nonneg j
  have hπ := Real.pi_pos
  set η₁ := η * (height l * Real.pi) / (16 * K * (freq j + 1)) with hη₁
  filter_upwards [h.geo (show 0 < η₁ by positivity)] with T ⟨b1, _, k1, k2, hv, _, g0, _, _, _⟩ y hy
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  have hk0 : 0 < k := by linarith
  have b0 : 0 < half z w T := lt_of_lt_of_le (by positivity) b1
  have e1 : mode j (y / half z w T) = Real.sin (freq j * (y / half z w T) + freq j) := by
    rw [mode, Two.angle, freq]; congr 1; ring
  rw [e1]
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  have e2 : freq j * (y / half z w T) + freq j - (freq j / height l * k * y + freq j) =
      -(freq j * y * k / (height l * half z w T) * (half z w T - height l / k)) := by
    field_simp
    ring
  rw [e2, abs_neg, abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg hf, abs_of_pos hk0,
    abs_of_pos (by positivity : 0 < height l * half z w T)]
  have q1 : freq j * |y| * k / (height l * half z w T) ≤
      (freq j + 1) * (1 / K) * (2 * K) / (height l * (Real.pi / (8 * K))) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
    have : freq j ≤ freq j + 1 := by linarith
    gcongr
  calc _ ≤ (freq j + 1) * (1 / K) * (2 * K) / (height l * (Real.pi / (8 * K))) * (η₁ * v) :=
        mul_le_mul q1 g0 (abs_nonneg _) (by positivity)
    _ = _ := by rw [hη₁]; field_simp; ring

/-- The height of the comparison. -/
def top (K : ℝ) : ℝ := 1 / (8 * K)

/-- The mean of the transform on a vertical segment of fixed length. -/
def avg (P : Measure ℝ) (a : ℝ → ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (K T A : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..top K, tilted P a μ f T (A + y * Complex.I)

/-- The mean of the mode, in the frame of the law. -/
def target (P : Measure ℝ) (a : ℝ → ℝ) (K ρ : ℝ) (j : ℕ) (T : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..top K, (1 - spread (posHalf P) (negHalf P) a T / 4 * y ^ 2) *
    Real.sin (ρ * halfGap (posHalf P) (negHalf P) a T * y + freq j)

theorem int_scale {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) {b y₀ y₁ : ℝ} (hb : 0 < b)
    (h1 : -b ≤ y₀) (h2 : y₀ ≤ y₁) (h3 : y₁ ≤ b) :
    ∫ y in y₀..y₁, h (y / b) ≤ b * ∫ x in (-1 : ℝ)..1, h x := by
  rw [intervalIntegral.integral_comp_div _ hb.ne', smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  refine intervalIntegral.integral_mono_interval ?_ (div_le_div_of_nonneg_right h2 hb.le) ?_
    (Eventually.of_forall h0) (hc.intervalIntegrable _ _)
  · rw [le_div_iff₀ hb]; linarith
  · rw [div_le_one hb]; exact h3

theorem mean_rest_re {h : ℝ → ℝ} (hc : Continuous h) {D : ℝ} (hD : 0 ≤ D)
    (h1 : ∫ x in (-1 : ℝ)..1, h x ^ 2 ≤ D ^ 2) : ∫ x in (-1 : ℝ)..1, |h x| ≤ 2 * D := by
  have h2 := sq_int_le (u := fun x ↦ (h x : ℂ)) (by fun_prop)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith

/-- The profile in terms of a transform with its winning mode. -/
theorem Won.profile (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) : ∃ D, 0 < D ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ T in atTop, coef (wave μ f z z' w T) j ≠ 0 ∧ Continuous (wave μ f z z' w T) ∧
      size (wave μ f z z' w) T ≤ 2 * ‖coef (wave μ f z z' w T) j‖ ^ 2 ∧
      ∫ x in (-1 : ℝ)..1, ‖wave μ f z z' w T x / coef (wave μ f z z' w T) j - mode j x‖ ^ 2 ≤
        (D * spread (posHalf P) (negHalf P) a T) ^ 2 ∧
      ∫ x in (-1 : ℝ)..1, ((wave μ f z z' w T x / coef (wave μ f z z' w T) j).re - mode j x) ^ 2 ≤
        (η * spread (posHalf P) (negHalf P) a T) ^ 2 := by
  obtain ⟨V', Vx, Vxx, Γ, κ₀, C₁, T₁, hT₁, ht⟩ := h.fine.tame h.ends h.bal h.slow h.dens h.zero h.index
    h.size_pos h.wins
  obtain ⟨D, hD, h1⟩ := ht.profile
  refine ⟨D, hD, fun η hη ↦ ?_⟩
  filter_upwards [h1, ht.profile_re hη, ht.late,
    h.wins.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), h.size_pos]
    with T g1 g2 ⟨hT, h0, _, _⟩ g3 g4
  refine ⟨h0, ht.flow.cont_V hT, ?_, g1, g2⟩
  rw [lt_div_iff₀ g4] at g3
  linarith

/-- The real part of a product with an exponential close to one. -/
theorem point_re {E U : ℂ} {φ s q x B : ℝ} (hE : ‖E‖ ≤ B) (hB : B ≤ 1) (hφ : |φ| ≤ 1)
    (hq : |E.re + q| ≤ x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : |φ - s| ≤ x) :
    |(Complex.exp E * U).re - (1 - q) * s| ≤ (B ^ 2 + 2 * x) + (B ^ 2 + B) * ‖U - φ‖ + |U.re - φ| := by
  have hB0 : 0 ≤ B := (norm_nonneg E).trans hE
  set r := ‖U - φ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hU : ‖U‖ ≤ r + 1 := by
    have := norm_add_le (U - φ) (φ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (add_le_add_right hφ _)
  have e : (Complex.exp E * U).re - (1 - q) * s = ((Complex.exp E - 1 - E) * U).re + (E * (U - φ)).re +
      (E.re + q) * φ + (U.re - φ) + (1 - q) * (φ - s) := by
    have e3 : Complex.exp E * U = (Complex.exp E - 1 - E) * U + E * (U - φ) + E * φ + U := by ring
    rw [e3, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal]
    ring
  have t1 : |((Complex.exp E - 1 - E) * U).re| ≤ B ^ 2 * (r + 1) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul ((Complex.norm_exp_sub_one_sub_id_le (hE.trans hB)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hE 2)) hU (norm_nonneg _) (sq_nonneg _)
  have t2 : |(E * (U - φ)).re| ≤ B * r := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hE hr0
  have t3 : |(E.re + q) * φ| ≤ x := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hφ).trans hq
  have t4 : |(1 - q) * (φ - s)| ≤ x := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hs
    rw [abs_le]; constructor <;> linarith
  rw [e]
  have a0 := abs_add_le (((Complex.exp E - 1 - E) * U).re + (E * (U - φ)).re + (E.re + q) * φ +
    (U.re - φ)) ((1 - q) * (φ - s))
  have a1 := abs_add_le (((Complex.exp E - 1 - E) * U).re + (E * (U - φ)).re + (E.re + q) * φ) (U.re - φ)
  have a2 := abs_add_le (((Complex.exp E - 1 - E) * U).re + (E * (U - φ)).re) ((E.re + q) * φ)
  have a3 := abs_add_le ((Complex.exp E - 1 - E) * U).re (E * (U - φ)).re
  linarith

theorem point_im {E U : ℂ} {φ B : ℝ} (hE : ‖E‖ ≤ B) (hB : B ≤ 1) (hφ : |φ| ≤ 1) :
    |(Complex.exp E * U).im| ≤ 2 * B + 3 * ‖U - φ‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg E).trans hE
  set r := ‖U - φ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hU : ‖U‖ ≤ r + 1 := by
    have := norm_add_le (U - φ) (φ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (add_le_add_right hφ _)
  have e : (Complex.exp E * U).im = ((Complex.exp E - 1) * U).im + (U - φ).im := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, ← Complex.add_im]
    congr 1; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have t1 := Complex.abs_im_le_norm ((Complex.exp E - 1) * U)
  have t2 : |(U - φ).im| ≤ r := Complex.abs_im_le_norm _
  rw [norm_mul] at t1
  have t3 : ‖Complex.exp E - 1‖ * ‖U‖ ≤ 2 * B * (r + 1) :=
    mul_le_mul ((Complex.norm_exp_sub_one_le (hE.trans hB)).trans (by linarith)) hU (norm_nonneg _)
      (by positivity)
  have t4 : B * r ≤ 1 * r := mul_le_mul_of_nonneg_right hB hr0
  linarith

set_option maxHeartbeats 1000000 in
/-- **The mean on the own segment.** -/
theorem Won.avg_own (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) : ∃ C₂, 0 < C₂ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop,
      |(avg P a μ f K T (mid z w T) / coef (wave μ f z z' w T) j).re -
        target P a K (freq j / height l) j T| ≤ η * spread (posHalf P) (negHalf P) a T ∧
      |(avg P a μ f K T (mid z w T) / coef (wave μ f z z' w T) j).im| ≤
        C₂ * spread (posHalf P) (negHalf P) a T := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hC := h.fine.track.nonneg
  have hπ := Real.pi_gt_three
  obtain ⟨D, hD, hprof⟩ := h.profile
  set N := K * (C + 1) + 2 / K ^ 2 + C / K with hN
  have hN0 : 0 < N := by positivity
  set B := 4 * height l / K with hBd
  have hB0 : 0 < B := by positivity
  have hY : 0 < top K := by rw [top]; positivity
  set Y := top K with hYd
  refine ⟨2 * N * Y + 3 * (2 * B * D), by positivity, fun η hη ↦ ?_⟩
  set η₂ := η / (8 * B) with hη₂
  set η₁ := η / (8 * Y) with hη₁
  have lim : Tendsto (fun T ↦ (Y * N ^ 2 + (N ^ 2 + N) * (2 * B * D)) *
      spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by simpa using h.slow.lim.const_mul _
  have limN : Tendsto (fun T ↦ N * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.slow.lim.const_mul N
  filter_upwards [hprof η₂ (by positivity), h.geo one_pos, h.exponent (show 0 < η₁ by positivity),
    h.angle (show 0 < η₁ by positivity), lim.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)),
    limN.eventually (gt_mem_nhds one_pos)]
    with T ⟨h0, cV, _, p1, p2⟩ ⟨b1, b2, _, _, hv, hv1, _, _, _, _⟩ e1 e2 g1 g2
  have b0 : 0 < half z w T := lt_of_lt_of_le (by positivity) b1
  have hYb : Y ≤ half z w T := by
    refine le_trans ?_ b1
    rw [hYd, top]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hYK : Y ≤ 1 / K := by
    rw [hYd, top]; exact one_div_le_one_div_of_le hK (by linarith)
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set M := coef (wave μ f z z' w T) j with hM
  set b := half z w T with hb
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  let u : ℝ → ℂ := fun x ↦ wave μ f z z' w T x / M
  have cu : Continuous u := cV.div_const M
  have cm := continuous_mode j
  let r₁ : ℝ → ℝ := fun x ↦ ‖u x - mode j x‖
  let r₂ : ℝ → ℝ := fun x ↦ |(u x).re - mode j x|
  have cr1 : Continuous r₁ := by fun_prop
  have cre : Continuous fun x ↦ (u x).re := Complex.continuous_re.comp cu
  have cr2 : Continuous r₂ := by fun_prop
  have m1 : ∫ y in (0 : ℝ)..Y, r₁ (y / b) ≤ 2 * B * D * v := by
    refine (int_scale cr1 (fun x ↦ norm_nonneg _) b0 (by linarith) hY.le hYb).trans ?_
    have q := mean_rest cu (by positivity) p1
    calc _ ≤ B * (2 * (D * v)) := mul_le_mul b2 q
          (intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ norm_nonneg _) hB0.le
      _ = _ := by ring
  have m2 : ∫ y in (0 : ℝ)..Y, r₂ (y / b) ≤ η / 4 * v := by
    refine (int_scale cr2 (fun x ↦ abs_nonneg _) b0 (by linarith) hY.le hYb).trans ?_
    have q := mean_rest_re (h := fun x ↦ (u x).re - mode j x) (by fun_prop) (by positivity) p2
    calc _ ≤ B * (2 * (η₂ * v)) := mul_le_mul b2 q
          (intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ abs_nonneg _) hB0.le
      _ = _ := by rw [hη₂]; field_simp; norm_num
  let G : ℝ → ℂ := fun y ↦ Complex.exp (shiftE P a z z' w T y) * u (y / b)
  have cE : Continuous fun y ↦ shiftE P a z z' w T y := by unfold shiftE; fun_prop
  have cG : Continuous G := by fun_prop
  have eG : avg P a μ f K T (mid z w T) / M = ∫ y in (0 : ℝ)..Y, G y := by
    rw [avg, div_eq_inv_mul, ← cint_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only
    rw [tilted_eq b0.ne']
    simp only [G, u]
    rw [div_eq_mul_inv]; ring
  have cGre : Continuous fun y ↦ (G y).re := Complex.continuous_re.comp cG
  have cGim : Continuous fun y ↦ (G y).im := Complex.continuous_im.comp cG
  have ere : (∫ y in (0 : ℝ)..Y, G y).re = ∫ y in (0 : ℝ)..Y, (G y).re := cint_re cG _ _
  have eim : (∫ y in (0 : ℝ)..Y, G y).im = ∫ y in (0 : ℝ)..Y, (G y).im := cint_im cG _ _
  have cr1' : Continuous fun y ↦ r₁ (y / b) := cr1.comp (continuous_id.div_const b)
  have cr2' : Continuous fun y ↦ r₂ (y / b) := cr2.comp (continuous_id.div_const b)
  have hyK (y : ℝ) (hy : y ∈ Ioc 0 Y) : |y| ≤ 1 / K := by rw [abs_of_pos hy.1]; exact hy.2.trans hYK
  have hqy (y : ℝ) (hy : y ∈ Ioc 0 Y) : v / 4 * y ^ 2 ≤ 1 := by
    have s1 : 2 / K ^ 2 ≤ N := by
      have : 0 ≤ K * (C + 1) + C / K := by positivity
      rw [hN]; linarith
    have s2 : y ^ 2 ≤ 1 / K ^ 2 := by
      rw [← sq_abs, ← one_div_pow]; exact pow_le_pow_left₀ (abs_nonneg y) (hyK y hy) 2
    have s3 : v * y ^ 2 ≤ v * N := by
      refine mul_le_mul_of_nonneg_left (s2.trans (le_trans ?_ s1)) hv.le
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  constructor
  · rw [eG, ere, target, ← intervalIntegral.integral_sub (cGre.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hY.le (g := fun y ↦
      ((N * v) ^ 2 + 2 * (η₁ * v)) + ((N * v) ^ 2 + N * v) * r₁ (y / b) + r₂ (y / b))
      (Eventually.of_forall fun y hy ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)).trans ?_
    · have hy1 := hyK y hy
      exact point_re (e1 y hy1).1 g2.le (abs_mode_le j _) (e1 y hy1).2 (by positivity) (hqy y hy)
        (e2 y hy1)
    · rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (cr2'.intervalIntegrable _ _), intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
      have q1 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ (N * v) ^ 2 + N * v)
      have q2 : Y * (2 * (η₁ * v)) = η / 4 * v := by rw [hη₁]; field_simp; ring
      have q3 := mul_le_mul_of_nonneg_right g1.le hv.le
      have q4 : ((N * v) ^ 2 + N * v) * (2 * B * D * v) ≤ (N ^ 2 + N) * v * (2 * B * D * v) := by
        have s1 : (N * v) ^ 2 ≤ N ^ 2 * v := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [sq]; exact mul_le_of_le_one_left hv.le hv1
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have q5 : 0 ≤ η * v := by positivity
      have q6 : (Y * N ^ 2 + (N ^ 2 + N) * (2 * B * D)) * v * v =
          Y * (N * v) ^ 2 + (N ^ 2 + N) * v * (2 * B * D * v) := by ring
      rw [q6] at q3
      rw [mul_add]
      linarith
  · rw [eG, eim, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hY.le (g := fun y ↦
      2 * (N * v) + 3 * r₁ (y / b)) (Eventually.of_forall fun y hy ↦ ?_)
      (by apply Continuous.intervalIntegrable; fun_prop)).trans ?_
    · exact point_im (e1 y (hyK y hy)).1 g2.le (abs_mode_le j _)
    · rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
      have e : (2 * N * Y + 3 * (2 * B * D)) * v = Y * (2 * (N * v)) + 3 * (2 * B * D * v) := by ring
      rw [e]
      linarith

end MMSE.Two
