import Bounded.Compare
import Bounded.WholeLaw

/-! Every continuous zero follows one fixed index at late times. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- The limiting heights, `(n + 1 / 2) π`. -/
def height (n : ℤ) : ℝ := (n + 1 / 2) * π

/-- Distance to the zeros of the hyperbolic cosine. -/
theorem dist_cosh_zero (w : ℂ) :
    ‖w - (height ⌊w.im / π⌋ : ℝ) * Complex.I‖ ≤ π / 2 * ‖Complex.cosh w‖ := by
  have hπ := pi_pos
  set n := ⌊w.im / π⌋ with hn
  set y := w.im - height n with hy
  have h1 : (n : ℝ) * π ≤ w.im := by rw [← le_div_iff₀ hπ]; exact Int.floor_le _
  have h2 : w.im < (n + 1) * π := by rw [← div_lt_iff₀ hπ]; exact Int.lt_floor_add_one _
  have hy' : |y| ≤ π / 2 := by
    rw [abs_le, hy, height]; constructor <;> linarith
  have e1 : w - (height n : ℝ) * Complex.I = (w.re : ℂ) + (y : ℝ) * Complex.I := by
    rw [hy]
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast; ring
  have e2 : ‖Complex.cosh w‖ ^ 2 = sinh w.re ^ 2 + cos w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h3 : Complex.cosh w = (cosh w.re * cos w.im : ℝ) + (sinh w.re * sin w.im : ℝ) *
        Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast; ring
    rw [h3]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have h4 := cosh_sq w.re
    have h5 := sin_sq_add_cos_sq w.im
    linear_combination cos w.im ^ 2 * h4 + sinh w.re ^ 2 * h5
  have e3 : cos w.im ^ 2 = sin y ^ 2 := by
    have h6 : w.im = y + π / 2 + n * π := by rw [hy, height]; ring
    have h7 : cos w.im = (-1) ^ n * cos (y + π / 2) := by rw [h6, cos_add_int_mul_pi]
    have h8 : (((-1 : ℝ) ^ n) ^ 2) = 1 := by
      rcases Int.even_or_odd n with h9 | h9
      · rw [h9.neg_one_zpow, one_pow]
      · rw [h9.neg_one_zpow, neg_one_sq]
    rw [h7, cos_add_pi_div_two, mul_pow, h8, one_mul, neg_sq]
  have e4 : 2 / π * |y| ≤ |sin y| := mul_abs_le_abs_sin hy'
  have e5 : |w.re| ≤ |sinh w.re| := by
    rcases le_total 0 w.re with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (sinh_nonneg_iff.mpr h0)]
      exact self_le_sinh_iff.mpr h0
    · rw [abs_of_nonpos h0, abs_of_nonpos (sinh_nonpos_iff.mpr h0)]
      exact neg_le_neg (sinh_le_self_iff.mpr h0)
  have e6 : 2 / π ≤ 1 := by rw [div_le_one hπ]; exact two_le_pi
  have e7 : (2 / π * ‖w - (height n : ℝ) * Complex.I‖) ^ 2 ≤ ‖Complex.cosh w‖ ^ 2 := by
    have h8 : ‖w - (height n : ℝ) * Complex.I‖ ^ 2 = w.re ^ 2 + y ^ 2 := by
      rw [e1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    rw [mul_pow, h8, e2, e3, mul_add]
    refine add_le_add ?_ ?_
    · have h9 : w.re ^ 2 ≤ sinh w.re ^ 2 := sq_le_sq.mpr e5
      have h10 : (2 / π) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) e6
      nlinarith [sq_nonneg w.re]
    · rw [← mul_pow]
      refine sq_le_sq.mpr ?_
      rwa [abs_mul, abs_of_pos (show 0 < 2 / π by positivity)]
  have e8 := abs_le_of_sq_le_sq e7 (norm_nonneg _)
  have e9 := (le_abs_self _).trans e8
  calc ‖w - (height n : ℝ) * Complex.I‖ =
        π / 2 * (2 / π * ‖w - (height n : ℝ) * Complex.I‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left e9 (by positivity)

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- Half of the distance between the two conditional means. -/
def halfGap (p n : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := (mean p a T - mean n a T) / 2

/-- At late times a zero near the balance point is close to a zero of the hyperbolic cosine. -/
theorem cosh_small (h : Balance p n K b a a') (U : ℝ) : ∃ C T₁, 0 ≤ C ∧ b < T₁ ∧
    ∀ T, T₁ ≤ T → K / 2 ≤ halfGap p n a T ∧ halfGap p n a T ≤ 2 * K ∧
      ∀ u : ℂ, ‖u‖ ≤ U → whole p n T (a T + u) = 0 →
        ‖Complex.cosh (halfGap p n a T * u)‖ ≤ C * spread p n a T := by
  have hK := h.pos
  obtain ⟨q, hq1, hqU⟩ : ∃ q : ℝ, 1 ≤ q ∧ U ≤ K / 4 * q := by
    refine ⟨max 1 (4 * U / K), le_max_left _ _, ?_⟩
    have := le_max_right 1 (4 * U / K)
    rw [div_le_iff₀ hK] at this
    linarith
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = 3 * q * exp ((2 * K * (K + K / 8) + K ^ 2) * (2 * q)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = twoCost K (K / 8) * (q * E) := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF, twoCost]; positivity
  have hsm : ∀ᶠ T in atTop, spread p n a T < 1 / F :=
    h.tendsto_spread.eventually_lt_const (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hsm
  refine ⟨2 * exp (2 * K * U) * F, max (T₁ + 2 * q + 1) T₂, by positivity,
    lt_max_of_lt_left (by linarith), fun T hT ↦ ?_⟩
  have hT1 : T₁ + 2 * q + 1 ≤ T := (le_max_left _ _).trans hT
  have hTs := hT₂ T ((le_max_right _ _).trans hT)
  obtain ⟨-, m1, m2⟩ := hl T (by linarith)
  have m1' := abs_le.mp m1
  have m2' := abs_le.mp m2
  have hk1 : K / 2 ≤ halfGap p n a T := by rw [halfGap]; linarith
  have hk2 : halfGap p n a T ≤ 2 * K := by rw [halfGap]; linarith
  refine ⟨hk1, hk2, fun u hu hz ↦ ?_⟩
  have hU0 : 0 ≤ U := (norm_nonneg u).trans hu
  have hA : ∀ s ∈ Icc (T - q - 1) (T + q), |a' s| ≤ K / 8 ∧ K ≤ mean p a s - mean n a s :=
    fun s hs ↦ by
      obtain ⟨l1, l2, l3⟩ := hl s (by linarith [hs.1])
      exact ⟨l1, by linarith [(abs_le.mp l2).1, (abs_le.mp l3).2]⟩
  have hI := h.window_le_spread (T := T) hq1 (by linarith) fun t ht ↦ (hl t (by linarith [ht.1])).1
  rw [← hE] at hI
  have hcost : twoCost K (K / 8) * (q * ∫ s in (T - q - 1)..(T + q), spread p n a s) ≤
      F * spread p n a T := by
    have hc : 0 < twoCost K (K / 8) := by rw [twoCost]; positivity
    calc _ ≤ twoCost K (K / 8) * (q * (E * spread p n a T)) := by gcongr
      _ = _ := by rw [hF]; ring
  have hFs : F * spread p n a T ≤ 1 := by
    rw [lt_div_iff₀ hF0] at hTs; linarith
  have hu' (v : ℂ) (hv : ‖v‖ = ‖u‖) : ‖v‖ + K / 4 * ‖(0 : ℂ)‖ ≤ K / 4 * q := by
    rw [norm_zero, hv]; linarith
  have n1 := h.near_right hq1 (by linarith) hA (κ := K / 4) (by positivity) (by linarith)
    (hu' u rfl) (hcost.trans hFs)
  have n2 := h.near_left hq1 (by linarith) hA (κ := K / 4) (by positivity) (by linarith)
    (hu' (-u) (norm_neg u)) (hcost.trans hFs)
  obtain ⟨c, hc, hw⟩ := h.whole_eq (S := T) (L := 0) (by linarith) 0 u
  simp only [add_zero, mul_zero, sub_zero, Complex.ofReal_zero] at hw
  rw [hz] at hw
  have hb := (mul_eq_zero.mp hw.symm).resolve_left hc
  rw [both, refl] at hb
  change ‖cfactor (lawAt p a T) 1 (halfGap p n a T) (mean p a T) 0 u - 1‖ ≤ _ at n1
  change ‖cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 (halfGap p n a T)
    (mean (n.map Neg.neg) (fun T ↦ -a T) T) 0 (-u) - 1‖ ≤ _ at n2
  change Complex.exp (halfGap p n a T * u) *
    cfactor (lawAt p a T) 1 (halfGap p n a T) (mean p a T) 0 u +
    Complex.exp (-halfGap p n a T * u) *
    cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 (halfGap p n a T)
      (mean (n.map Neg.neg) (fun T ↦ -a T) T) 0 (-u) = 0 at hb
  generalize cfactor (lawAt p a T) 1 (halfGap p n a T) (mean p a T) 0 u = g at *
  generalize cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 (halfGap p n a T)
    (mean (n.map Neg.neg) (fun T ↦ -a T) T) 0 (-u) = G at *
  generalize halfGap p n a T = k at *
  have hexp (σ : ℂ) (hσ : ‖σ‖ = k) : ‖Complex.exp (σ * u)‖ ≤ exp (2 * K * U) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
    rw [norm_mul, hσ]
    exact mul_le_mul hk2 hu (norm_nonneg _) (by positivity)
  have hk0 : 0 ≤ k := by linarith
  have b1 := hexp k (by rw [Complex.norm_real, Real.norm_of_nonneg hk0])
  have b2 := hexp (-k) (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hk0])
  have e1 : Complex.cosh (k * u) =
      -(Complex.exp (k * u) * (g - 1) + Complex.exp (-k * u) * (G - 1)) / 2 := by
    rw [Complex.cosh, ← neg_mul]
    linear_combination hb / 2
  have hn1 := n1.trans (mul_le_mul_of_nonneg_left hcost zero_le_two)
  have hn2 := n2.trans (mul_le_mul_of_nonneg_left hcost zero_le_two)
  rw [e1, norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have f1 := mul_le_mul b1 hn1 (norm_nonneg _) (exp_pos _).le
  have f2 := mul_le_mul b2 hn2 (norm_nonneg _) (exp_pos _).le
  linarith

end Balance

/-- The integer part of a continuous function is constant if no value is an integer. -/
theorem floor_const {f : ℝ → ℝ} {T₁ : ℝ} (hf : ContinuousOn f (Ici T₁))
    (hne : ∀ T, T₁ ≤ T → ∀ m : ℤ, f T ≠ m) : ∀ T, T₁ ≤ T → ⌊f T⌋ = ⌊f T₁⌋ := by
  have key {x y : ℝ} (hx : T₁ ≤ x) (hy : T₁ ≤ y) : ¬⌊f x⌋ < ⌊f y⌋ := fun hlt ↦ by
    have h1 : f x ≤ (⌊f y⌋ : ℝ) := by
      have h3 := Int.lt_floor_add_one (f x)
      have h4 : (⌊f x⌋ : ℝ) + 1 ≤ ⌊f y⌋ := by exact_mod_cast hlt
      linarith
    obtain ⟨s, hs, he⟩ := isPreconnected_Ici.intermediate_value (mem_Ici.mpr hx)
      (mem_Ici.mpr hy) hf ⟨h1, Int.floor_le (f y)⟩
    exact hne s hs _ he
  exact fun T hT ↦ le_antisymm (not_lt.mp (key le_rfl hT)) (not_lt.mp (key hT le_rfl))

/-- **Proposition `index`.** For a law on `[-K, K]` with both end points in the support, every
continuous zero follows one fixed index, with an error at most a multiple of the variances. -/
theorem Ends.index {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K : ℝ} (h : Ends ρ K) :
    ∃ a a' : ℝ → ℝ, Balance (posHalf ρ) (negHalf ρ) K 0 a a' ∧
      ∀ (z : ℝ → ℂ) (T₀ : ℝ), ContinuousOn z (Ici T₀) → (∀ T, T₀ ≤ T → heat ρ T (z T) = 0) →
        ∃ (n : ℤ) (C T₁ : ℝ), ∀ T, T₁ ≤ T →
          ‖z T - (a T + (height n / Balance.halfGap (posHalf ρ) (negHalf ρ) a T : ℝ) *
            Complex.I)‖ ≤ C * spread (posHalf ρ) (negHalf ρ) a T := by
  have := h.halves.neZero_right
  have := h.halves.neZero_left
  have hK := h.pos
  obtain ⟨a, a', hb, hz⟩ := h.zero_bounded
  refine ⟨a, a', hb, fun z T₀ hc h0 ↦ ?_⟩
  obtain ⟨B, T₁, hB⟩ := hz z T₀ hc h0
  obtain ⟨C, T₂, hC, hT₂, hcosh⟩ := hb.cosh_small (2 * B)
  set k := Balance.halfGap (posHalf ρ) (negHalf ρ) a with hk
  set v := spread (posHalf ρ) (negHalf ρ) a with hv
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
    (hb.tendsto_spread.eventually_lt_const (show (0 : ℝ) < 1 / (C + 1) by positivity))
  obtain ⟨T₄, hT₄⟩ : ∃ T₄ : ℝ, T₄ = max (max T₀ T₁) (max T₂ T₃) := ⟨_, rfl⟩
  have t0 : T₀ ≤ T₄ := by rw [hT₄]; exact (le_max_left _ _).trans (le_max_left _ _)
  have t1 : T₁ ≤ T₄ := by rw [hT₄]; exact (le_max_right _ _).trans (le_max_left _ _)
  have t2 : T₂ ≤ T₄ := by rw [hT₄]; exact (le_max_left _ _).trans (le_max_right _ _)
  have t3 : T₃ ≤ T₄ := by rw [hT₄]; exact (le_max_right _ _).trans (le_max_right _ _)
  let w : ℝ → ℂ := fun T ↦ k T * (z T - a T)
  have hw (T : ℝ) (hT : T₄ ≤ T) : ‖Complex.cosh (w T)‖ ≤ C * v T := by
    obtain ⟨b1, b2⟩ := hB T (t1.trans hT)
    refine (hcosh T (t2.trans hT)).2.2 (z T - a T) ?_ ?_
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      linarith
    · rw [add_sub_cancel, whole_half h]; exact h0 T (t0.trans hT)
  have hw1 (T : ℝ) (hT : T₄ ≤ T) : ‖Complex.cosh (w T)‖ < 1 := by
    have h1 := hT₃ T (t3.trans hT)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ v T := hb.spread_nonneg T
    linarith [hw T hT]
  have hkc : ContinuousOn k (Ioi 0) := fun T hT ↦ by
    obtain ⟨m, h1, -⟩ := hasDerivAt_mean_abs (μ := posHalf ρ) hb.abs_right hb.shift hb.cont hT
      le_rfl
    obtain ⟨m', h2, -⟩ := hasDerivAt_mean_abs (μ := negHalf ρ) hb.abs_left hb.shift hb.cont hT
      le_rfl
    exact ((h1.sub h2).div_const 2).continuousAt.continuousWithinAt
  have hsub : Ici T₄ ⊆ Ioi 0 := fun T hT ↦ hT₂.trans_le (t2.trans hT)
  have hac : ContinuousOn a (Ici T₄) := fun T hT ↦
    (hb.shift T (hsub hT)).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Ici T₄) :=
    (Complex.continuous_ofReal.comp_continuousOn (hkc.mono hsub)).mul
      ((hc.mono (Ici_subset_Ici.mpr t0)).sub (Complex.continuous_ofReal.comp_continuousOn hac))
  have hfl := floor_const (f := fun T ↦ (w T).im / π) (T₁ := T₄)
    ((Complex.continuous_im.comp_continuousOn hwc).div_const π) fun T hT m hm ↦ by
      -- at an integer the hyperbolic cosine has modulus at least one
      have h1 : (w T).im = m * π := by
        dsimp only at hm; rw [← hm]; field_simp
      have h2 : Complex.cosh (w T) = (cosh (w T).re * cos (w T).im : ℝ) +
          (sinh (w T).re * sin (w T).im : ℝ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (w T)]
        rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
        push_cast; ring
      have h3 := Complex.abs_re_le_norm (Complex.cosh (w T))
      rw [h2] at h3
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h3
      rw [← h2, abs_mul, h1, abs_cos_int_mul_pi, mul_one, abs_of_pos (cosh_pos _)] at h3
      linarith [one_le_cosh (w T).re, hw1 T hT]
  refine ⟨⌊(w T₄).im / π⌋, π / 2 * C * (2 / K), T₄, fun T hT ↦ ?_⟩
  have h1 := dist_cosh_zero (w T)
  have h2 := hfl T hT
  dsimp only at h2
  rw [h2] at h1
  set N := ⌊(w T₄).im / π⌋
  have hk1 : K / 2 ≤ k T := (hcosh T (t2.trans hT)).1
  have hk0 : 0 < k T := by linarith
  have hkne : (k T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have e1 : w T - (height N : ℝ) * Complex.I =
      k T * (z T - (a T + (height N / k T : ℝ) * Complex.I)) := by
    simp only [w]
    push_cast
    field_simp
    ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (hw T hT) (by positivity))
  have h4 : K / 2 * ‖z T - (a T + (height N / k T : ℝ) * Complex.I)‖ ≤ π / 2 * (C * v T) :=
    (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)).trans h3
  calc _ = 2 / K * (K / 2 * ‖z T - (a T + (height N / k T : ℝ) * Complex.I)‖) := by field_simp
    _ ≤ 2 / K * (π / 2 * (C * v T)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end MMSE.Bounded.Tilt
