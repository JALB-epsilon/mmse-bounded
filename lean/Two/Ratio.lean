import Two.Shift

/-! Two segments with the same function: the winning components agree up to the two means of the modes,
with an error that is small compared with the variances. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

theorem freq_add_two (j m : ℕ) : freq (j + 2 * m) = freq j + m * Real.pi := by
  rw [freq, freq]; push_cast; ring

/-- The logarithm of the size of the mean of a mode. -/
def tlog (P : Measure ℝ) (a : ℝ → ℝ) (K ρ : ℝ) (j : ℕ) (T : ℝ) : ℝ := Real.log |target P a K ρ j T|

/-- Modes of the same parity have the same mean up to the sign. -/
theorem target_parity (P : Measure ℝ) (a : ℝ → ℝ) (K ρ : ℝ) (j m : ℕ) (T : ℝ) :
    target P a K ρ (j + 2 * m) T = (-1) ^ m * target P a K ρ j T := by
  rw [target, target, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  dsimp only
  rw [freq_add_two, ← add_assoc, Real.sin_add_nat_mul_pi]
  ring

theorem abs_target_parity (P : Measure ℝ) (a : ℝ → ℝ) (K ρ : ℝ) {i j : ℕ} (h : i % 2 = j % 2) (T : ℝ) :
    |target P a K ρ i T| = |target P a K ρ j T| := by
  have e (n : ℕ) : |target P a K ρ n T| = |target P a K ρ (n % 2) T| := by
    conv_lhs => rw [← Nat.mod_add_div n 2]
    rw [target_parity, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [e i, e j, h]

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {l l₁ l₂ : ℕ}
  {z z' z'' w w' z₁ z₁' z₁'' w₁ w₁' z₂ z₂' z₂'' w₂ w₂' : ℝ → ℂ} {C T₀ C₁ T₁ C₂ T₂ : ℝ}
  {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} {j j₁ j₂ : ℕ}

theorem top_pos {K : ℝ} (hK : 0 < K) : 0 < top K := by rw [top]; positivity

omit [IsFiniteMeasure P] in
/-- The mean of a mode is bounded. -/
theorem target_le {K ρ T : ℝ} (hK : 0 < K) (hv0 : 0 ≤ spread (posHalf P) (negHalf P) a T)
    (hv : spread (posHalf P) (negHalf P) a T / 4 * top K ^ 2 ≤ 1 / 2) (j : ℕ) :
    |target P a K ρ j T| ≤ top K := by
  have hY := top_pos hK
  have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := top K) (C := 1)
    (f := fun y ↦ (1 - spread (posHalf P) (negHalf P) a T / 4 * y ^ 2) *
      Real.sin (ρ * halfGap (posHalf P) (negHalf P) a T * y + freq j)) fun y hy ↦ by
      rw [uIoc_of_le hY.le] at hy
      have h1 : spread (posHalf P) (negHalf P) a T / 4 * y ^ 2 ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2 2) (by positivity)).trans hv
      have h2 : 0 ≤ spread (posHalf P) (negHalf P) a T / 4 * y ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_one₀ ?_ (abs_nonneg _) (Real.abs_sin_le_one _)
      rw [abs_le]; constructor <;> linarith
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hY, one_mul] at q
  exact q

omit [IsFiniteMeasure P] in
/-- The mean of a mode stays away from zero. -/
theorem target_low {K ρ T : ℝ} (hK : 0 < K) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hk : K / 2 ≤ halfGap (posHalf P) (negHalf P) a T)
    (hk2 : halfGap (posHalf P) (negHalf P) a T ≤ 2 * K)
    (hv0 : 0 ≤ spread (posHalf P) (negHalf P) a T)
    (hv : spread (posHalf P) (negHalf P) a T / 4 * top K ^ 2 ≤ 1 / 2) (j : ℕ) :
    ρ * K * top K ^ 2 / 16 ≤ |target P a K ρ j T| := by
  have hY := top_pos hK
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set k := halfGap (posHalf P) (negHalf P) a T with hkd
  have hk0 : 0 < k := by linarith
  have e0 : |target P a K ρ j T| = |target P a K ρ (j % 2) T| :=
    abs_target_parity P a K ρ (Nat.mod_mod j 2).symm T
  have ang (y : ℝ) (hy : y ∈ Icc 0 (top K)) : 0 ≤ ρ * k * y ∧ ρ * k * y ≤ 1 / 4 := by
    refine ⟨mul_nonneg (by positivity) hy.1, ?_⟩
    calc ρ * k * y ≤ 1 * (2 * K) * top K := by
          have := hy.1; have := hy.2; gcongr
      _ = 1 / 4 := by rw [top]; field_simp; norm_num
  have low : ∀ y ∈ Icc 0 (top K), ρ * K / 8 * y ≤
      (1 - v / 4 * y ^ 2) * Real.sin (ρ * k * y + freq (j % 2)) := fun y hy ↦ by
    obtain ⟨x0, x1⟩ := ang y hy
    have h1 : v / 4 * y ^ 2 ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 2) (by positivity)).trans hv
    have h2 : ρ * k * y / 2 ≤ Real.sin (ρ * k * y + freq (j % 2)) := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · rw [h, freq]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        rcases x0.eq_or_lt with h3 | h3
        · rw [← h3]; simp
        · have := Real.sin_gt_sub_cube h3 (by linarith)
          nlinarith [mul_pos h3 h3]
      · rw [h, freq]
        simp only [Nat.cast_one, one_mul]
        rw [Real.sin_add_pi_div_two]
        have := Real.one_sub_sq_div_two_le_cos (x := ρ * k * y)
        nlinarith
    have h3 : ρ * K / 8 * y ≤ 1 / 2 * (ρ * k * y / 2) := by
      have : ρ * (K / 2) * y ≤ ρ * k * y := by
        have := hy.1; gcongr
      linarith
    refine h3.trans (mul_le_mul (by linarith) h2 (by positivity) (by linarith))
  have i1 := intervalIntegral.integral_mono_on (μ := volume) hY.le
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y ↦ (1 - v / 4 * y ^ 2) *
      Real.sin (ρ * k * y + freq (j % 2))).intervalIntegrable _ _) low
  have i2 : ∫ y in (0 : ℝ)..top K, ρ * K / 8 * y = ρ * K * top K ^ 2 / 16 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [e0]
  refine le_trans ?_ (le_abs_self _)
  rw [← i2]
  exact i1

theorem log_sub_le {x y r e : ℝ} (hr : 0 < r) (hy : r ≤ y) (h : |x - y| ≤ e) (he : e ≤ r / 2) :
    0 < x ∧ |Real.log x - Real.log y| ≤ 2 / r * e := by
  have h1 := abs_le.mp h
  have hy0 : 0 < y := hr.trans_le hy
  have hx : r / 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans h
  refine ⟨hx0, ?_⟩
  rw [← Real.log_div hx0.ne' hy0.ne', abs_le]
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  have h3 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have e1 : Real.log (y / x) = -Real.log (x / y) := by rw [← Real.log_inv, inv_div]
  have h4 : x / y - 1 ≤ 2 / r * e := by
    rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
    have : 2 / r * e * r ≤ 2 / r * e * y := mul_le_mul_of_nonneg_left hy (by positivity)
    have e2 : 2 / r * e * r = 2 * e := by field_simp
    linarith
  have h5 : y / x - 1 ≤ 2 / r * e := by
    rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
    have : 2 / r * e * (r / 2) ≤ 2 / r * e * x := mul_le_mul_of_nonneg_left hx (by positivity)
    have e2 : 2 / r * e * (r / 2) = e := by field_simp
    linarith
  constructor <;> linarith

/-- The norm of a complex number that is almost real. -/
theorem norm_near {g : ℂ} {t r e m : ℝ} (hr : 0 < r) (ht : r ≤ |t|) (h1 : |g.re - t| ≤ e)
    (h2 : |g.im| ≤ m) (he : e ≤ r / 2) : |‖g‖ - (|t|)| ≤ e + 2 / r * m ^ 2 := by
  have a1 := abs_abs_sub_abs_le_abs_sub g.re t
  have a2 := abs_le.mp (a1.trans h1)
  have a3 : r / 2 ≤ |g.re| := by linarith
  have a4 := Complex.abs_re_le_norm g
  have hg : 0 < ‖g‖ := by linarith
  have a5 : ‖g‖ - |g.re| ≤ 2 / r * m ^ 2 := by
    have b1 : ‖g‖ ^ 2 = |g.re| ^ 2 + |g.im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]; ring
    have b2 : |g.im| ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have b3 : (‖g‖ - |g.re|) * (r / 2) ≤ m ^ 2 := by
      have b4 : (‖g‖ - |g.re|) * (r / 2) ≤ (‖g‖ - |g.re|) * (‖g‖ + |g.re|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have b5 : ‖g‖ - |g.re| ≤ m ^ 2 / (r / 2) := by rwa [le_div_iff₀ (by positivity)]
    calc _ ≤ _ := b5
      _ = _ := by field_simp
  rw [abs_le]
  constructor <;> linarith [a2.1, a2.2]

/-- **The size of the mean** on a segment near the own segment. -/
theorem Won.log_at (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) {C₃ η : ℝ} (hC₃ : 0 ≤ C₃)
    (hη : 0 < η) : ∀ᶠ T in atTop, ∀ A : ℝ,
      |A - mid z w T| ≤ C₃ * spread (posHalf P) (negHalf P) a T →
        |Real.log ‖avg P a μ f K T A‖ - Real.log ‖coef (wave μ f z z' w T) j‖ -
          tlog P a K (freq j / height l) j T| ≤
            η * spread (posHalf P) (negHalf P) a T := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hf := freq_ge h.index
  have hY := top_pos hK
  have hρ : 0 < freq j / height l := by positivity
  have hρ1 : freq j / height l ≤ 1 := by
    rw [div_le_one hh, ← freq_height, freq, freq]
    have : (j : ℝ) ≤ ((2 * l + 1 : ℕ) : ℝ) := by exact_mod_cast h.le
    have := Real.pi_pos
    gcongr
  set ρ := freq j / height l with hρd
  set r := ρ * K * top K ^ 2 / 16 with hrd
  have hr : 0 < r := by positivity
  obtain ⟨C₂, hC₂, own⟩ := h.avg_own
  obtain ⟨C₇, hC₇, shift⟩ := h.avg_shift hC₃
  set η₁ := η * r / 8 with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have lim (c : ℝ) : Tendsto (fun T ↦ c * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.slow.lim.const_mul c
  obtain ⟨D, _, hprof⟩ := h.profile
  filter_upwards [own η₁ hη₁0, shift η₁ hη₁0, h.geo one_pos, hprof 1 one_pos,
    (lim (top K ^ 2 / 4)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (lim (2 * η₁ + η * r / 4)).eventually (gt_mem_nhds (show 0 < r / 2 by positivity)),
    (lim (2 / r * (C₂ + C₇) ^ 2)).eventually (gt_mem_nhds (show 0 < η * r / 4 by positivity))]
    with T g1 g2 ⟨_, _, k1, k2, hv, _⟩ ⟨hM, _⟩ e1 e2 e3 A hA
  obtain ⟨g3, g4⟩ := g2 A hA
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set M := coef (wave μ f z z' w T) j with hMd
  set t := target P a K ρ j T with htd
  have ht : r ≤ |t| := target_low hK hρ hρ1 k1 k2 hv.le (by linarith) j
  have eg : avg P a μ f K T A / M = avg P a μ f K T (mid z w T) / M +
      (avg P a μ f K T A - avg P a μ f K T (mid z w T)) / M := by ring
  have p1 : |(avg P a μ f K T A / M).re - t| ≤ 2 * η₁ * v := by
    rw [eg, Complex.add_re, add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    linarith [g1.1]
  have p2 : |(avg P a μ f K T A / M).im| ≤ (C₂ + C₇) * v := by
    rw [eg, Complex.add_im]
    refine (abs_add_le _ _).trans ?_
    linarith [g1.2]
  have s0 : 0 < η * r / 4 * v := by positivity
  have p3 := norm_near hr ht p1 p2 (by linarith)
  have s1 : 2 / r * ((C₂ + C₇) * v) ^ 2 ≤ η * r / 4 * v := by
    calc _ = 2 / r * (C₂ + C₇) ^ 2 * v * v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3.le hv.le
  obtain ⟨n0, p4⟩ := log_sub_le hr ht (p3.trans (add_le_add_right s1 _)) (by linarith)
  have hA0 : ‖avg P a μ f K T A‖ ≠ 0 := by
    rw [norm_div] at n0
    intro h0
    rw [h0, zero_div] at n0
    exact lt_irrefl _ n0
  rw [norm_div, Real.log_div hA0 (norm_ne_zero_iff.mpr hM)] at p4
  rw [tlog]
  refine p4.trans (le_of_eq ?_)
  rw [hη₁]
  field_simp
  ring

/-- **Two segments.** The ratio of the winning components is the ratio of the two means. -/
theorem Won.compare (h₁ : Won P K a a' l₁ z₁ z₁' z₁'' w₁ w₁' C₁ T₁ μ f K₁ j₁)
    (h₂ : Won P K a a' l₂ z₂ z₂' z₂'' w₂ w₂' C₂ T₂ μ f K₁ j₂) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, |Real.log ‖coef (wave μ f z₁ z₁' w₁ T) j₁‖ -
      Real.log ‖coef (wave μ f z₂ z₂' w₂ T) j₂‖ -
        (tlog P a K (freq j₂ / height l₂) j₂ T -
          tlog P a K (freq j₁ / height l₁) j₁ T)| ≤
            η * spread (posHalf P) (negHalf P) a T := by
  have c1 := h₁.fine.track.nonneg
  have c2 := h₂.fine.track.nonneg
  filter_upwards [h₁.log_at (show 0 ≤ C₁ + C₂ + 2 by positivity) (half_pos hη),
    h₂.log_at le_rfl (half_pos hη), h₁.geo one_pos, h₂.geo one_pos]
    with T g1 g2 ⟨_, _, _, _, hv, _, _, m1, _⟩ ⟨_, _, _, _, _, _, _, m2, _⟩
  have q1 := g1 (mid z₂ w₂ T) (by
    have e : mid z₂ w₂ T - mid z₁ w₁ T = (mid z₂ w₂ T - a T) - (mid z₁ w₁ T - a T) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith)
  have q2 := g2 (mid z₂ w₂ T) (by simp)
  rw [abs_le] at q1 q2 ⊢
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]

/-- The ratio of the winning components is bounded. -/
theorem Won.compare_bound (h₁ : Won P K a a' l₁ z₁ z₁' z₁'' w₁ w₁' C₁ T₁ μ f K₁ j₁)
    (h₂ : Won P K a a' l₂ z₂ z₂' z₂'' w₂ w₂' C₂ T₂ μ f K₁ j₂) : ∃ B, ∀ᶠ T in atTop,
      |Real.log ‖coef (wave μ f z₁ z₁' w₁ T) j₁‖ -
        Real.log ‖coef (wave μ f z₂ z₂' w₂ T) j₂‖| ≤ B := by
  have hK := h₁.ends.pos
  have hY := top_pos hK
  have key {l j : ℕ} {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ}
      (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) : ∃ B, ∀ᶠ T in atTop,
        |tlog P a K (freq j / height l) j T| ≤ B := by
    have hh := height_pos l
    have hf := freq_ge h.index
    have hρ : 0 < freq j / height l := by positivity
    have hρ1 : freq j / height l ≤ 1 := by
      rw [div_le_one hh, ← freq_height, freq, freq]
      have : (j : ℝ) ≤ ((2 * l + 1 : ℕ) : ℝ) := by exact_mod_cast h.le
      have := Real.pi_pos
      gcongr
    set r := freq j / height l * K * top K ^ 2 / 16 with hr
    have hr0 : 0 < r := by positivity
    have lim : Tendsto (fun T ↦ top K ^ 2 / 4 * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
      simpa using h.slow.lim.const_mul (top K ^ 2 / 4)
    refine ⟨|Real.log r| + |Real.log (top K)|, ?_⟩
    filter_upwards [h.geo one_pos, lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with T ⟨_, _, k1, k2, hv, _⟩ e1
    have b1 := target_low hK hρ hρ1 k1 k2 hv.le (by linarith) j
    have b2 := target_le (P := P) (a := a) (ρ := freq j / height l) (T := T) hK hv.le (by linarith) j
    have b3 := Real.log_le_log hr0 b1
    have b4 := Real.log_le_log (hr0.trans_le b1) b2
    rw [tlog, abs_le]
    constructor <;> linarith [neg_abs_le (Real.log r), le_abs_self (Real.log (top K)),
      abs_nonneg (Real.log r), abs_nonneg (Real.log (top K))]
  obtain ⟨B₁, hB₁⟩ := key h₁
  obtain ⟨B₂, hB₂⟩ := key h₂
  refine ⟨B₁ + B₂ + 1, ?_⟩
  filter_upwards [hB₁, hB₂, h₁.compare h₂ one_pos, h₁.geo one_pos]
    with T b1 b2 b3 ⟨_, _, _, _, hv, hv1, _⟩
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- With the same ratio of the frequencies and the same parity the two components agree. -/
theorem Won.compare_same (h₁ : Won P K a a' l₁ z₁ z₁' z₁'' w₁ w₁' C₁ T₁ μ f K₁ j₁)
    (h₂ : Won P K a a' l₂ z₂ z₂' z₂'' w₂ w₂' C₂ T₂ μ f K₁ j₂)
    (hρ : freq j₁ / height l₁ = freq j₂ / height l₂) (hj : j₁ % 2 = j₂ % 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, |Real.log ‖coef (wave μ f z₁ z₁' w₁ T) j₁‖ -
      Real.log ‖coef (wave μ f z₂ z₂' w₂ T) j₂‖| ≤ η * spread (posHalf P) (negHalf P) a T := by
  filter_upwards [h₁.compare h₂ hη] with T h
  rwa [hρ, tlog, tlog, abs_target_parity P a K _ hj, sub_self, sub_zero] at h

end MMSE.Two
