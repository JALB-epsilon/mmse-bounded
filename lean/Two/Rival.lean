import Two.Unique
import Two.Slower

/-! The transform of the difference of two laws is won by a mode lower than the one of the laws. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K C T₂ : ℝ}
  {a a' b b' u : ℝ → ℝ}

/-- The common error function is summed and tends to zero. -/
theorem Pair.both (h : Pair P R K a a' b b' C T₂ u) : ∃ T₁, 1 ≤ T₁ ∧ T₂ ≤ T₁ ∧
    Summed (both₂ P R a b u) T₁ ∧ Tendsto (both₂ P R a b u) atTop (𝓝 0) ∧
    ContinuousOn (both₂ P R a b u) (Ioi T₁) ∧ ∀ T, T₁ < T → 0 ≤ both₂ P R a b u T ∧
      spread (posHalf P) (negHalf P) a T ≤ both₂ P R a b u T := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have := h.endR.halves.neZero_right
  have := h.endR.halves.neZero_left
  obtain ⟨S₁, hS₁, i1⟩ := h.balP.integrable_spread
  obtain ⟨S₂, hS₂, i2⟩ := h.balR.integrable_spread
  set S := max (max S₁ S₂) (max T₂ 1) with hS
  have s1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have s2 : S₂ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have s3 : T₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have s4 : 1 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS0 : 0 ≤ S := by linarith
  have cP : ContinuousOn (spread (posHalf P) (negHalf P) a) (Ioi S) :=
    h.balP.continuousOn_spread.mono (Ioi_subset_Ioi hS0)
  have cR : ContinuousOn (spread (posHalf R) (negHalf R) b) (Ioi S) :=
    h.balR.continuousOn_spread.mono (Ioi_subset_Ioi hS0)
  have ct : ContinuousOn (total P R a b) (Ioi S) := cP.add cR
  have cu : ContinuousOn u (Ioi S) := h.cont.mono (Ioi_subset_Ioi s3)
  have it : IntegrableOn (total P R a b) (Ioi S) :=
    (i1.mono_set (Ioi_subset_Ici s1)).add (i2.mono_set (Ioi_subset_Ici s2))
  have hu : ∀ T, S < T → 0 ≤ u T := fun T hT ↦ (h.shift T (s3.trans_lt hT)).1
  have lu : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h.lim
    · filter_upwards [eventually_gt_atTop S] with T hT using hu T hT
    · filter_upwards [eventually_gt_atTop S] with T hT
      exact le_mul_of_one_le_left (hu T hT) (by linarith)
  refine ⟨S, s4, s3, (Summed.of_integrable it ct).add (h.sum.mono s3), ?_, ct.add cu, fun T hT ↦ ?_⟩
  · have := h.total_lim.add lu
    rw [add_zero] at this
    exact this
  · have h1 := h.balP.spread_nonneg T
    have h2 := h.balR.spread_nonneg T
    have h3 := hu T hT
    have e : both₂ P R a b u T = spread (posHalf P) (negHalf P) a T +
      spread (posHalf R) (negHalf R) b T + u T := rfl
    rw [e]
    constructor <;> linarith

/-- **The zeros of the difference give a track.** -/
theorem Pair.track (h : Pair P R K a a' b b' C T₂ u) {l : ℕ} {z y : ℝ → ℂ} {C₀ T₀ : ℝ}
    (hc : Symm.Common P R a b l l z y C₀ T₀) : ∃ (z' z'' w w' : ℝ → ℂ) (C₁ T₁ : ℝ),
      Track P a l z z' z'' w w' (both₂ P R a b u) C₁ T₁ ∧ T₀ ≤ T₁ ∧
      Tied z y w T₁ ∧ ∀ T, T₁ < T → tr volume (tails P R) T (z T + w T) = 0 := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  obtain ⟨S₁, hS₁, -, hsum, hlim, -, hb⟩ := h.both
  obtain ⟨z', z'', C₁, S₂, hC₁, hS₂, h20, cz', cz'', sp⟩ := speed h.endP h.balP hc.left
  obtain ⟨w, w', C₂, S₃, hC₂, hS₃, h30, cw', htied, hw⟩ := exists_diff_zero h.endP h.endR h.balP h.balR hc
    h.nonneg h.gap h.slope h.shift h.lim
  set S := max S₁ (max S₂ S₃) with hS
  have s1 : S₁ ≤ S := le_max_left _ _
  have s2 : S₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have s3 : S₃ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  set C₃ := |C₀| + C₁ + C₂ with hC₃
  have q0 := abs_nonneg C₀
  have up (c : ℝ) (hc : c ≤ C₃) (T : ℝ) (hT : S < T) : c * both₂ P R a b u T ≤ C₃ * both₂ P R a b u T :=
    mul_le_mul_of_nonneg_right hc (hb T (s1.trans_lt hT)).1
  have low (c : ℝ) (hc0 : 0 ≤ c) (T : ℝ) (hT : S < T) : c * spread (posHalf P) (negHalf P) a T ≤
      c * both₂ P R a b u T := mul_le_mul_of_nonneg_left (hb T (s1.trans_lt hT)).2 hc0
  refine ⟨z', z'', w, w', C₃, S, ⟨by positivity, hS₁.trans s1, fun T hT ↦ (sp T (s2.trans_lt hT)).1,
    fun T hT ↦ (sp T (s2.trans_lt hT)).2.1, fun T hT ↦ (hw T (s3.trans_lt hT)).2.1,
    cz'.mono (Ioi_subset_Ioi s2), cz''.mono (Ioi_subset_Ioi s2), cw'.mono (Ioi_subset_Ioi s3),
    fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT ↦ ?_,
    fun T hT ↦ (hb T (s1.trans_lt hT)).1, hsum.mono s1, hlim, ?_⟩, h20.trans s2,
    fun T hT ↦ htied T (s3.trans_lt hT), fun T hT ↦ (hw T (s3.trans_lt hT)).1⟩
  · refine (hc.left.near T (h20.trans (s2.trans hT.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (h.balP.spread_nonneg T)).trans ?_
    exact (low _ q0 T hT).trans (up _ (by linarith) T hT)
  · exact (sp T (s2.trans_lt hT)).2.2.1.trans ((low _ hC₁ T hT).trans (up _ (by linarith) T hT))
  · exact (sp T (s2.trans_lt hT)).2.2.2.trans ((low _ hC₁ T hT).trans (up _ (by linarith) T hT))
  · exact (hw T (s3.trans_lt hT)).2.2.2.1.trans (up _ (by linarith) T hT)
  · exact (hw T (s3.trans_lt hT)).2.2.2.2.trans (up _ (by linarith) T hT)
  · refine squeeze_zero_norm' (a := fun T ↦ C₂ * (T * u T + total P R a b T)) ?_ ?_
    · filter_upwards [eventually_gt_atTop S₃] with T hT using (hw T hT).2.2.1
    · simpa using (h.lim.add h.total_lim).const_mul C₂

variable {l : ℕ} {z z' z'' w w' : ℝ → ℂ} {g : ℝ → ℝ} {C₀ T₀ : ℝ}

/-- A continuous rate has a primitive. -/
theorem exists_primitive {f : ℝ → ℝ} {T₀ : ℝ} (hf : ContinuousOn f (Ioi T₀)) :
    ∃ Ω : ℝ → ℝ, ∀ T, T₀ < T → HasDerivAt Ω (f T) T := by
  refine ⟨fun T ↦ ∫ t in (T₀ + 1)..T, f t, fun T hT ↦ ?_⟩
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hf.continuousAt (Ioi_mem_nhds hT))
  · refine (hf.mono fun t ht ↦ ?_).intervalIntegrable
    exact (lt_min (lt_add_one T₀) hT).trans_le ht.1
  · exact hf.stronglyMeasurableAtFilter isOpen_Ioi T hT

omit [IsProbabilityMeasure P] in
/-- The points of the segment stay in a fixed disc, and the gauge is bounded. -/
theorem Track.disc [IsFiniteMeasure P] (h : Track P a l z z' z'' w w' g C₀ T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') : ∃ U M T₁, 0 ≤ U ∧ 0 ≤ M ∧ T₀ < T₁ ∧
      ∀ T, T₁ ≤ T → ‖z T + w T - a T‖ ≤ U ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖point (mid z w) (half z w) T x - a T‖ ≤ U ∧
        |half z w T * imPart z' T * x ^ 2 / 2| ≤ M := by
  have hK := hB.pos
  have hh := height_pos l
  obtain ⟨S₁, hS₁, hgeo⟩ := h.geometry hP hB
  obtain ⟨C₁, S₂, hC₁, hS₂, hco, -⟩ := h.coefs hP hB
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp ((h.lim.const_mul C₁).eventually
    (gt_mem_nhds (show C₁ * 0 < 1 by simp)))
  set B := 4 * height l / K with hBd
  have hB0 : 0 < B := by positivity
  refine ⟨2 + 2 * B, B, max S₁ (max S₂ S₃), by positivity, hB0.le, lt_max_of_lt_left hS₁,
    fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨i1, i2, i3⟩ := hT
  obtain ⟨k1, -, b1, b2, b3, b4, b5⟩ := hgeo T i1
  obtain ⟨-, c1, -⟩ := hco T i2
  have hT0 : T₀ < T := hS₁.trans_le i1
  have b0 : 0 < half z w T := lt_of_lt_of_le (by positivity) b1
  have hc : |imPart z' T| ≤ 1 := c1.trans (hS₃ T i3).le
  have mid_near : |mid z w T - a T| ≤ 2 := by
    have h1 := (Complex.abs_re_le_norm _).trans (h.near T hT0)
    have e : (z T - (a T + (height l / halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I)).re =
      (z T).re - a T := by simp
    rw [e] at h1
    have h2 := (Complex.abs_re_le_norm _).trans b5
    have e3 : mid z w T - a T = ((z T).re - a T) + (w T).re := by rw [mid, Complex.add_re]; ring
    rw [e3]
    exact (abs_add_le _ _).trans (by linarith)
  have pt (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      ‖point (mid z w) (half z w) T x - a T‖ ≤ 2 + 2 * B := by
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    have e : point (mid z w) (half z w) T x - a T = ((mid z w T - a T : ℝ) : ℂ) +
        ((half z w T * x : ℝ) : ℂ) * Complex.I := by rw [point]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos b0]
    have := mul_le_mul b2 hx1 (abs_nonneg _) hB0.le
    linarith
  refine ⟨?_, fun x hx ↦ ⟨pt x hx, ?_⟩⟩
  · have := pt 1 ⟨by norm_num, le_rfl⟩
    have e : point (mid z w) (half z w) T 1 = z T + w T := by
      rw [point, Complex.ofReal_one, mul_one]; exact Complex.re_add_im _
    rwa [e] at this
  · have hx2 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos b0, abs_two, abs_of_nonneg (sq_nonneg x)]
    have h1 := mul_le_mul b2 hc (abs_nonneg _) hB0.le
    have h2 := mul_le_mul h1 hx2 (sq_nonneg x) (by positivity)
    linarith

set_option maxHeartbeats 1000000 in
/-- **A lower mode wins.** -/
theorem Pair.rival (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R)
    (t : Track P a l z z' z'' w w' (both₂ P R a b u) C₀ T₀)
    (h0 : ∀ T, T₀ < T → tr volume (tails P R) T (z T + w T) = 0) :
    ∃ (j : ℕ) (Ω : ℝ → ℝ) (c C₁ T₁ : ℝ), 1 ≤ j ∧ j < 2 * l + 1 ∧ 0 < c ∧ T₀ < T₁ ∧
      Tendsto (fun T ↦ ‖coef (wave volume (tails P R) z z' w T) j‖ ^ 2 /
        Two.size (wave volume (tails P R) z z' w) T) atTop (𝓝 1) ∧
      ∀ T, T₁ ≤ T → HasDerivAt Ω (heatK z w T * freq j ^ 2 + rate₀ z z' w T) T ∧
        0 < Two.size (wave volume (tails P R) z z' w) T ∧
        c * Real.exp (Ω T) ≤ ‖coef (wave volume (tails P R) z z' w T) j‖ ∧
        ‖coef (wave volume (tails P R) z z' w T) j‖ ≤ C₁ * Real.exp (Ω T) := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have hK := h.endP.pos
  have hh := height_pos l
  obtain ⟨S₀, hS₀, -, -, -, -, hboth⟩ := h.both
  obtain ⟨S₁, hS₁, hgeo⟩ := t.geometry h.endP h.balP
  obtain ⟨D₁, S₂, hD₁, hS₂, hco, hrate⟩ := t.coefs h.endP h.balP
  obtain ⟨U, M, S₃, hU, hM, hS₃, hdisc⟩ := t.disc h.endP h.balP
  obtain ⟨D₂, S₄, hD₂, hS₄, hsm⟩ := h.small hU
  obtain ⟨D₃, S₅, hD₃, hS₅, hmass⟩ := mass_rate h.endP h.balP
  set V := wave volume (tails P R) z z' w with hV
  set κ₀ := K ^ 2 / (32 * height l ^ 2) with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  have hg0 := t.lim
  have small_g (c : ℝ) : Tendsto (fun T ↦ c * both₂ P R a b u T) atTop (𝓝 0) := by
    simpa using hg0.const_mul c
  obtain ⟨S₆, hS₆⟩ := eventually_atTop.mp ((small_g D₁).eventually
    (gt_mem_nhds (show (0 : ℝ) < 2 * κ₀ by positivity)))
  set S := max (max (max S₀ S₁) (max S₂ S₃)) (max (max S₄ S₅) S₆) with hS
  have j0 : S₀ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have j1 : S₁ ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have j2 : S₂ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have j3 : S₃ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have j4 : S₄ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have j5 : S₅ ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have j6 : S₆ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hTS : T₀ < S := hS₁.trans_le j1
  have hS1 : 1 ≤ S := hS₄.trans j4
  have pos (T : ℝ) (hT : S ≤ T) : 0 < half z w T := by
    obtain ⟨-, -, b1, -⟩ := hgeo T (j1.trans hT)
    exact lt_of_lt_of_le (by positivity) b1
  obtain ⟨c1, c2, c3, c4, c5⟩ := t.cont hTS pos
  -- the slack of every mode is summed
  have hslack (j : ℕ) : Summed (slack (lag₁ z z' w w') (lag₂ z z' w w') (pot₀ z z' z'' w w') j)
      (S + 1) := by
    refine Summed.of_le (g := fun T ↦ (D₁ + (freq j + 1) * (2 * D₁)) * both₂ P R a b u T)
      ((t.sum.mono hTS.le).const_mul _) (c5.add (continuousOn_const.mul (c3.abs.add c4.abs)))
      fun T hT ↦ ?_
    obtain ⟨-, -, -, q1, q2, q3⟩ := hco T (j2.trans hT.le)
    have hf := freq_nonneg j
    rw [slack]
    refine (abs_add_le _ _).trans ?_
    have e : |(freq j + 1) * (|lag₁ z z' w w' T| + |lag₂ z z' w w' T|)| =
        (freq j + 1) * (|lag₁ z z' w w' T| + |lag₂ z z' w w' T|) := abs_of_nonneg (by positivity)
    rw [e]
    have := mul_le_mul_of_nonneg_left (add_le_add q1 q2) (by positivity : 0 ≤ freq j + 1)
    linarith
  obtain ⟨V', Vx, Vxx, p, hfl⟩ := t.flow (tails_dens hK.le h.endP.bound h.endR.bound) h0
    (hTS.trans (lt_add_one S)) fun T hT ↦ pos T (by linarith)
  have prim (j : ℕ) := exists_primitive ((c1.mul (continuousOn_const (c := freq j ^ 2))).add c2)
  -- the energy is positive
  have hE (T : ℝ) (hT : S + 1 < T) : 0 < Two.size V T :=
    size_pos hK.le h.endP.bound h.endR.bound hne (by linarith) (pos T (by linarith)).ne'
      (hfl.cont_V hT)
  -- the energy is small compared with the mode of the laws
  obtain ⟨Ω, hΩ⟩ := prim (2 * l + 1)
  obtain ⟨D₄, hD₄, hr⟩ := hrate (2 * l + 1)
  simp only [freq_height, div_self hh.ne', one_pow, one_mul] at hr
  choose! mpos lr hlr hlr' using hmass
  obtain ⟨M₁, hM₁⟩ := Summed.bound (g := both₂ P R a b u) (T₀ := S) (C := D₃ + D₄)
    (f := fun T ↦ Real.log (mom (posHalf P) a 0 T) - Ω T)
    (f' := fun T ↦ lr T - (heatK z w T * freq (2 * l + 1) ^ 2 + rate₀ z z' w T))
    (t.sum.mono hTS.le) fun T hT ↦ by
      refine ⟨(hlr T (j5.trans hT.le)).sub (hΩ T hT), ?_⟩
      have h1 := hlr' T (j5.trans hT.le)
      have h2 := hr T (j2.trans hT.le)
      have h3 := mul_le_mul_of_nonneg_left (hboth T (j0.trans_lt hT)).2 hD₃
      rw [freq_height]
      set q := (halfGap (posHalf P) (negHalf P) a T ^ 2 - middle (posHalf P) (negHalf P) a T ^ 2) / 2
      have e : lr T - (heatK z w T * height l ^ 2 + rate₀ z z' w T) =
          (lr T - q) - (heatK z w T * height l ^ 2 + rate₀ z z' w T - q) := by ring
      beta_reduce
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
  have hsup (T : ℝ) (hT : S < T) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      ‖V T x‖ ≤ Real.exp M * (D₂ * mom (posHalf P) a 0 T / T) := by
    obtain ⟨d1, d2⟩ := hdisc T (j3.trans hT.le)
    obtain ⟨d3, d4⟩ := d2 x hx
    have h1 := hsm T (j4.trans hT.le) _ _ d3 d1 (h0 T (hTS.trans hT))
    rw [hV, wave, seg, norm_mul, norm_gauge]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) h1 (norm_nonneg _) (Real.exp_pos _).le
    linarith [(abs_le.mp d4).1]
  have hsmall : Tendsto (fun T ↦ Two.size V T * Real.exp (-2 * Ω T)) atTop (𝓝 0) := by
    set L := 2 * (Real.exp M * D₂) ^ 2 * Real.exp (2 * M₁) with hL
    have h1 : Tendsto (fun T : ℝ ↦ L * (1 / T)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul L
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop (S + 1)] with T hT
      exact mul_nonneg (hE T hT).le (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop (S + 1)] with T hT
      have hT0 : 0 < T := by linarith
      have hTS' : S < T := by linarith
      have hm := mpos T (j5.trans hTS'.le)
      set m := mom (posHalf P) a 0 T with hmd
      have h2 : Two.size V T ≤ 2 * (Real.exp M * (D₂ * m / T)) ^ 2 := by
        have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
          (f := fun x ↦ ‖V T x‖ ^ 2) (C := (Real.exp M * (D₂ * m / T)) ^ 2) fun x hx ↦ by
            rw [uIoc_of_le (by norm_num)] at hx
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hsup T hTS' x (Ioc_subset_Icc_self hx)) 2
        have h4 := (le_abs_self _).trans h3
        have h5 : |(1 : ℝ) - -1| = 2 := by norm_num
        rw [h5] at h4
        change ∫ x in (-1 : ℝ)..1, ‖V T x‖ ^ 2 ≤ _
        linarith
      have h6 : m ^ 2 * Real.exp (-2 * Ω T) ≤ Real.exp (2 * M₁) := by
        have h7 := (abs_le.mp (hM₁ T hT.le)).2
        have h8 : m ^ 2 = Real.exp (2 * Real.log m) := by
          rw [two_mul, Real.exp_add, Real.exp_log hm, sq]
        rw [h8, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        change Real.log m - Ω T ≤ M₁ at h7
        linarith
      calc _ ≤ 2 * (Real.exp M * (D₂ * m / T)) ^ 2 * Real.exp (-2 * Ω T) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 2 * (Real.exp M * D₂) ^ 2 * (m ^ 2 * Real.exp (-2 * Ω T)) * (1 / T) ^ 2 := by
            field_simp
        _ ≤ 2 * (Real.exp M * D₂) ^ 2 * Real.exp (2 * M₁) * (1 / T) := by
            have h9 : (1 / T) ^ 2 ≤ 1 / T := by
              have h10 : 1 / T ≤ 1 := by rw [div_le_one hT0]; linarith
              have h11 : 0 ≤ 1 / T := by positivity
              nlinarith
            gcongr
  have lims : Tendsto (lag₁ z z' w w') atTop (𝓝 0) ∧ Tendsto (lag₂ z z' w w') atTop (𝓝 0) ∧
      Tendsto (pot₀ z z' z'' w w') atTop (𝓝 0) := by
    refine ⟨squeeze_zero_norm' ?_ (small_g D₁), squeeze_zero_norm' ?_ (small_g D₁),
      squeeze_zero_norm' ?_ (small_g D₁)⟩ <;>
    filter_upwards [eventually_ge_atTop S₂] with T hT
    exacts [(hco T hT).2.2.2.1, (hco T hT).2.2.2.2.1, (hco T hT).2.2.2.2.2]
  have hκ (T : ℝ) (hT : S + 1 < T) : κ₀ ≤ heatK z w T := (hco T (by linarith)).1
  obtain ⟨j, hj, hjl, hwin⟩ := hfl.slower hκ₀0 hκ hE
    (fun T hT ↦ by
      have h1 := (hco T (by linarith)).2.2.2.2.1
      have h2 := hS₆ T (by linarith)
      have h3 := hκ T hT
      linarith) lims.1 lims.2.1 lims.2.2 (fun T hT ↦ hΩ T (by linarith)) (hslack _) hsmall
  obtain ⟨Ω', hΩ'⟩ := prim j
  obtain ⟨c, C₁, S₇, hc, -, hS₇, hb⟩ := hfl.winner_size hE hwin (fun T hT ↦ hΩ' T (by linarith))
    (hslack j)
  exact ⟨j, Ω', c, C₁, S₇, hj, hjl, hc, by linarith, hwin, fun T hT ↦ ⟨hΩ' T (by linarith),
    hE T (hS₇.trans_le hT), hb T hT⟩⟩

end MMSE.Two
