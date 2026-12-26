import Two.Exact
import Two.Sharp
import Two.Profile

/-! The segment of a common zero when one end is not isolated: all errors are of the size of the
variances, the flow satisfies the hypotheses of the profile, and the winning component has an exact
rate up to the square of the variances. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- A track with errors of the size of the variances, the sharp height of the zero, and an
exponentially small correction. -/
structure Fine (P : Measure ℝ) (a : ℝ → ℝ) (l : ℕ) (z z' z'' w w' : ℝ → ℂ) (C T₀ : ℝ) : Prop where
  track : Track P a l z z' z'' w w' (spread (posHalf P) (negHalf P) a) C T₀
  height₀ : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, |(z T).im - height l / halfGap (posHalf P) (negHalf P) a T| ≤
    η * spread (posHalf P) (negHalf P) a T
  height₁ : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, |(z' T).im + height l /
    (2 * halfGap (posHalf P) (negHalf P) a T) * spread (posHalf P) (negHalf P) a T| ≤
    η * spread (posHalf P) (negHalf P) a T
  height₂ : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, |(z'' T).im| ≤ η * spread (posHalf P) (negHalf P) a T
  corr : ∃ c D, 0 < c ∧ 0 ≤ D ∧ ∀ᶠ T in atTop, ‖w T‖ ≤ D * Real.exp (-(c * T)) ∧
    ‖w' T‖ ≤ D * Real.exp (-(c * T))

section pair
variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}
  {a a' b b' u : ℝ → ℝ} {C T₂ : ℝ}

/-- **The common zeros give fine tracks** when one end is not isolated. -/
theorem Pair.fine (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R) (hal : ¬ Alone P K) {l : ℕ}
    {z y : ℝ → ℂ} {C₀ T₀ : ℝ} (hc : Symm.Common P R a b l l z y C₀ T₀) :
    ∃ (z' z'' w w' : ℝ → ℂ) (C₁ T₁ : ℝ), Fine P a l z z' z'' w w' C₁ T₁ ∧ T₀ ≤ T₁ ∧
      ∀ T, T₁ < T → tr volume (tails P R) T (z T + w T) = 0 := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  obtain ⟨z₁, z₂, w, w', C₁, S₁, t, hS₁, htied, h0⟩ := h.track hc
  obtain ⟨c, D, S₂, hc0, hD, hS₂, hcl⟩ := h.zeros hne t h0 hc
  obtain ⟨c₁, D₁, S₃, hc₁, hD₁, hS₃, hw⟩ := tied_small htied t.dw hc0 hD hcl
  obtain ⟨z', z'', C₂, S₄, hC₂, hS₄, h40, cz', cz'', sp⟩ := speed h.endP h.balP hc.left
  have slow := slow_spread h.endP h.balP hal
  obtain ⟨S₅, hS₅⟩ := eventually_atTop.mp (slow.exp hc₁ (show 0 < 1 / (D₁ + 1) by positivity))
  obtain ⟨S₆, hS₆, i6⟩ := h.balP.integrable_spread
  set S := max (max S₁ (max S₂ S₃)) (max S₄ (max S₅ (max S₆ 1))) with hS
  have s1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have s3 : S₃ ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have s4 : S₄ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have s5 : S₅ ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have s6 : S₆ ≤ S := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  have s7 : 1 ≤ S := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  have hv (T : ℝ) : 0 ≤ spread (posHalf P) (negHalf P) a T := h.balP.spread_nonneg T
  have small (T : ℝ) (hT : S < T) : D₁ * Real.exp (-(c₁ * T)) ≤ spread (posHalf P) (negHalf P) a T := by
    have h1 := hS₅ T (s5.trans hT.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hD₁
    have h3 : D₁ * (1 / (D₁ + 1) * spread (posHalf P) (negHalf P) a T) =
        D₁ / (D₁ + 1) * spread (posHalf P) (negHalf P) a T := by ring
    have h4 : D₁ / (D₁ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [h3] at h2
    exact h2.trans (mul_le_of_le_one_left (hv T) h4)
  set C₃ := |C₀| + C₂ + 1 with hC₃
  have q0 := abs_nonneg C₀
  have up {c : ℝ} (hc : c ≤ C₃) (T : ℝ) : c * spread (posHalf P) (negHalf P) a T ≤
      C₃ * spread (posHalf P) (negHalf P) a T := mul_le_mul_of_nonneg_right hc (hv T)
  have one (T : ℝ) (hT : S < T) : D₁ * Real.exp (-(c₁ * T)) ≤
      C₃ * spread (posHalf P) (negHalf P) a T := by
    have := up (c := 1) (by linarith) T
    rw [one_mul] at this
    exact (small T hT).trans this
  have dz (T : ℝ) (hT : S < T) := sp T (s4.trans_lt hT)
  refine ⟨z', z'', w, w', C₃, S, ⟨⟨by positivity, s7, fun T hT ↦ (dz T hT).1, fun T hT ↦ (dz T hT).2.1,
    fun T hT ↦ t.dw T (s1.trans_lt hT), cz'.mono (Ioi_subset_Ioi s4), cz''.mono (Ioi_subset_Ioi s4),
    t.cw'.mono (Ioi_subset_Ioi s1), fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT ↦ ?_,
    fun T hT ↦ ?_, fun T _ ↦ hv T, ?_, h.balP.tendsto_spread, t.small⟩, fun η hη ↦ ?_, fun η hη ↦ ?_,
    fun η hη ↦ ?_, ⟨c₁, D₁, hc₁, hD₁, ?_⟩⟩, hS₁.trans s1, fun T hT ↦ h0 T (s1.trans_lt hT)⟩
  · refine (hc.left.near T (h40.trans (s4.trans hT.le))).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self C₀) (hv T)).trans (up (by linarith) T)
  · exact (dz T hT).2.2.1.trans (up (by linarith) T)
  · exact (dz T hT).2.2.2.trans (up (by linarith) T)
  · exact (Complex.abs_im_le_norm _).trans ((hw T (s3.trans hT.le)).1.trans (one T hT))
  · exact (hw T (s3.trans hT.le)).2.trans (one T hT)
  · exact Summed.of_integrable (i6.mono_set (Ioi_subset_Ici s6))
      (h.balP.continuousOn_spread.mono (Ioi_subset_Ioi (by linarith)))
  · filter_upwards [sharp_zero h.endP h.balP hc.left hal
      (fun T hT ↦ ⟨(sp T hT).1, (sp T hT).2.1⟩) hη] with T hT using hT.1
  · filter_upwards [sharp_zero h.endP h.balP hc.left hal
      (fun T hT ↦ ⟨(sp T hT).1, (sp T hT).2.1⟩) hη] with T hT using hT.2.1
  · filter_upwards [sharp_zero h.endP h.balP hc.left hal
      (fun T hT ↦ ⟨(sp T hT).1, (sp T hT).2.1⟩) hη] with T hT using hT.2.2
  · filter_upwards [eventually_ge_atTop S₃] with T hT using hw T hT

end pair

/-- The potential of the flow on the segment. -/
def potl (z z' z'' w w' : ℝ → ℂ) : ℝ → ℝ → ℂ := pot (mid' z' w') (half z w) (half' z' w') (imPart z')
  (imPart z'') (rePart z') (rePart z'')

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' g : ℝ → ℝ} {l : ℕ}
  {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ}

omit [IsFiniteMeasure P] in
/-- The flow with its explicit potential. -/
theorem Track.flow' (h : Track P a l z z' z'' w w' g C T₀) {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ}
    (hf : Dens μ f K₁) (h0 : ∀ T, T₀ < T → tr μ f T (z T + w T) = 0) {T₁ : ℝ} (hT₁ : T₀ < T₁)
    (hg : ∀ T, T₁ ≤ T → 0 < half z w T) : ∃ V' Vx Vxx : ℝ → ℝ → ℂ,
      Flow (wave μ f z z' w) V' Vx Vxx (potl z z' z'' w w') (heatK z w) (rate₀ z z' w)
        (lag₁ z z' w w') (lag₂ z z' w w') (pot₀ z z' z'' w w') T₁ := by
  have re {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
      HasDerivAt (fun T ↦ (f T).re) f'.re T := Flow.hasDerivAt_re hf
  have im {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
      HasDerivAt (fun T ↦ (f T).im) f'.im T := Flow.hasDerivAt_im hf
  have sub : Ioi T₁ ⊆ Ioi T₀ := Ioi_subset_Ioi hT₁.le
  have cre {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi T₀)) : ContinuousOn (fun T ↦ (f T).re) (Ioi T₁) :=
    Complex.continuous_re.comp_continuousOn (hf.mono sub)
  have cim {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi T₀)) : ContinuousOn (fun T ↦ (f T).im) (Ioi T₁) :=
    Complex.continuous_im.comp_continuousOn (hf.mono sub)
  have hs : Seg (mid z w) (mid' z' w') (half z w) (half' z' w') (imPart z') (imPart z'') (rePart z')
      (rePart z'') T₁ :=
    ⟨fun T hT ↦ hg T hT.le, fun T hT ↦ re ((h.dz T (hT₁.trans hT)).add (h.dw T (hT₁.trans hT))),
      fun T hT ↦ im ((h.dz T (hT₁.trans hT)).add (h.dw T (hT₁.trans hT))),
      fun T hT ↦ im (h.dz' T (hT₁.trans hT)), fun T hT ↦ re (h.dz' T (hT₁.trans hT)),
      cre (h.cz'.add h.cw'), cim (h.cz'.add h.cw'), cim h.cz'', cre h.cz''⟩
  have e1 (T : ℝ) : (mid z w T : ℂ) + half z w T * Complex.I = z T + w T := Complex.re_add_im _
  have e2 (T : ℝ) : (mid z w T : ℂ) - half z w T * Complex.I = (starRingEnd ℂ) (z T + w T) := by
    rw [← e1, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring
  exact ⟨_, _, _, seg_flow hs hf (fun T hT ↦ by rw [e1]; exact h0 T (hT₁.trans hT))
    (fun T hT ↦ by rw [e2, tr_conj, h0 T (hT₁.trans hT), map_zero])⟩

/-- The real part of the potential. -/
theorem potl_re {T x : ℝ} (hb : 0 < half z w T) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(potl z z' z'' w w' T x).re + half z w T * imPart z'' T / 2 * x ^ 2| ≤
      (|imPart z' T| + |rePart z' T|) * ‖w' T‖ := by
  set q₁ := lag₁ z z' w w' T with hq₁
  set q₂ := lag₂ z z' w w' T with hq₂
  have h1 : half z w T * q₁ = (w' T).im := by
    rw [hq₁, lag₁, lag, half', imPart, Complex.add_im]; field_simp; ring
  have h2 : half z w T * q₂ = (w' T).re := by
    rw [hq₂, lag₂, lag, mid', rePart, Complex.add_re]; field_simp; ring
  have e1 : half' z' w' T = imPart z' T + half z w T * q₁ := by
    rw [h1, half', imPart, Complex.add_im]
  have e2 : potl z z' z'' w w' T x =
      ((-(half z w T * (q₁ * imPart z' T + imPart z'' T)) * x ^ 2 / 2 : ℝ) : ℂ) +
        ((half z w T * (q₁ * rePart z' T + rePart z'' T) * x : ℝ) : ℂ) * Complex.I +
        ((q₁ * x : ℝ) - (q₂ : ℝ) * Complex.I) * (((half z w T * imPart z' T * x : ℝ) : ℂ) -
          (half z w T * rePart z' T : ℝ) * Complex.I) := by
    have e3 : lag (imPart z') (half' z' w') (half z w) T = q₁ := rfl
    have e4 : lag (rePart z') (mid' z' w') (half z w) T = q₂ := rfl
    rw [potl, pot, gaugeT, gaugeX, e3, e4, e1]
    push_cast
    ring
  have e5 : (potl z z' z'' w w' T x).re + half z w T * imPart z'' T / 2 * x ^ 2 =
      imPart z' T * (w' T).im * (x ^ 2 / 2) - rePart z' T * (w' T).re := by
    rw [e2, ← h1, ← h2]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [e5]
  have hx2 : x ^ 2 / 2 ≤ 1 := by
    have : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
  refine (mul_le_of_le_one_right (by positivity) hx2).trans ?_
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)

omit [IsFiniteMeasure P] in
/-- The correction is small compared with the variances. -/
theorem Fine.corr_small (h : Fine P a l z z' z'' w w' C T₀)
    (hv : Slow (spread (posHalf P) (negHalf P) a)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, ‖w T‖ ≤ η * spread (posHalf P) (negHalf P) a T ∧
      ‖w' T‖ ≤ η * spread (posHalf P) (negHalf P) a T := by
  obtain ⟨c, D, hc, hD, h1⟩ := h.corr
  filter_upwards [h1, hv.exp hc (show 0 < η / (D + 1) by positivity), hv.pos] with T h2 h3 h4
  have h5 : D * Real.exp (-(c * T)) ≤ η * spread (posHalf P) (negHalf P) a T := by
    have h6 := mul_le_mul_of_nonneg_left h3 hD
    have h7 : D * (η / (D + 1) * spread (posHalf P) (negHalf P) a T) =
        D / (D + 1) * (η * spread (posHalf P) (negHalf P) a T) := by ring
    have h8 : D / (D + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [h7] at h6
    exact h6.trans (mul_le_of_le_one_left (by positivity) h8)
  exact ⟨h2.1.trans h5, h2.2.trans h5⟩

/-- **The flow on the segment is tame.** -/
theorem Fine.tame (h : Fine P a l z z' z'' w w' C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') (hv : Slow (spread (posHalf P) (negHalf P) a))
    {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} (hf : Dens μ f K₁)
    (h0 : ∀ T, T₀ < T → tr μ f T (z T + w T) = 0) {j : ℕ} (hj : 1 ≤ j)
    (hs : ∀ᶠ T in atTop, 0 < size (wave μ f z z' w) T)
    (hwin : Tendsto (fun T ↦ ‖coef (wave μ f z z' w T) j‖ ^ 2 / size (wave μ f z z' w) T) atTop (𝓝 1)) :
    ∃ (V' Vx Vxx : ℝ → ℝ → ℂ) (Γ : ℝ → ℝ) (κ₀ C₁ T₁ : ℝ), T₀ < T₁ ∧
      Tame (wave μ f z z' w) V' Vx Vxx (potl z z' z'' w w') (heatK z w) (rate₀ z z' w)
        (lag₁ z z' w w') (lag₂ z z' w w') (pot₀ z z' z'' w w') T₁
        (spread (posHalf P) (negHalf P) a) Γ κ₀ C₁ j := by
  have hK := hP.pos
  have hh := height_pos l
  obtain ⟨S₁, hS₁, hgeo⟩ := h.track.geometry hP hB
  obtain ⟨D₁, S₂, hD₁, hS₂, hco, -⟩ := h.track.coefs hP hB
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp hs
  set S := max S₁ (max S₂ S₃) with hS
  have j1 : S₁ ≤ S := le_max_left _ _
  have j2 : S₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have j3 : S₃ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hTS : T₀ < S := hS₁.trans_le j1
  have low (T : ℝ) (hT : S ≤ T) : height l / (4 * K) ≤ half z w T := (hgeo T (j1.trans hT)).2.2.1
  have pos (T : ℝ) (hT : S ≤ T) : 0 < half z w T := lt_of_lt_of_le (by positivity) (low T hT)
  obtain ⟨V', Vx, Vxx, hflow⟩ := h.track.flow' hf h0 hTS pos
  obtain ⟨c1, -, -⟩ := h.track.cont hTS pos
  obtain ⟨Γ, hΓ⟩ := exists_primitive c1
  refine ⟨V', Vx, Vxx, Γ, K ^ 2 / (32 * height l ^ 2), D₁ + 1, S, hTS, hflow, hv, by positivity,
    by positivity, hj, ?_, fun T hT ↦ hS₃ T (j3.trans hT.le), hwin, ?_, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop S] with T hT using ⟨hΓ T hT, (hco T (j2.trans hT.le)).1⟩
  · filter_upwards [eventually_ge_atTop S, hv.pos] with T hT h1
    have := (le_abs_self _).trans (hco T (j2.trans hT)).2.2.2.2.2
    linarith
  · set B := 4 * K / height l with hBd
    have hB0 : 0 < B := by positivity
    filter_upwards [eventually_ge_atTop S, h.corr_small hv (show 0 < η / (2 * B) by positivity)]
      with T hT ⟨_, h1⟩
    have b0 := pos T hT
    have i1 : 1 / half z w T ≤ B := by
      have := low T hT
      rw [hBd, div_le_div_iff₀ b0 hh]
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have r0 : 0 ≤ 1 / half z w T := by positivity
    have q1 : lag₁ z z' w w' T = (w' T).im * (1 / half z w T) := by
      rw [lag₁, lag, half', imPart, Complex.add_im]; ring
    have q2 : lag₂ z z' w w' T = (w' T).re * (1 / half z w T) := by
      rw [lag₂, lag, mid', rePart, Complex.add_re]; ring
    rw [q1, q2, abs_mul, abs_mul, abs_of_nonneg r0, ← add_mul]
    have h2 : |(w' T).im| + |(w' T).re| ≤ 2 * (η / (2 * B) * spread (posHalf P) (negHalf P) a T) := by
      linarith [Complex.abs_im_le_norm (w' T), Complex.abs_re_le_norm (w' T)]
    calc _ ≤ 2 * (η / (2 * B) * spread (posHalf P) (negHalf P) a T) * B :=
          mul_le_mul h2 i1 r0 ((by positivity : (0 : ℝ) ≤ |(w' T).im| + |(w' T).re|).trans h2)
      _ = _ := by field_simp
  · set B := 4 * height l / K with hBd
    have hB0 : 0 < B := by positivity
    have lim : Tendsto (fun T ↦ D₁ * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
      simpa using hv.lim.const_mul D₁
    filter_upwards [eventually_ge_atTop S, h.corr_small hv (show 0 < η / (2 * (K + 2)) by positivity),
      h.height₂ (η / B) (by positivity), hv.pos, lim.eventually (gt_mem_nhds one_pos)]
      with T hT ⟨_, h1⟩ h2 h3 h4 x hx
    have b0 := pos T hT
    have b2 := (hgeo T (j1.trans hT)).2.2.2.1
    obtain ⟨-, k1, k2, -⟩ := hco T (j2.trans hT)
    have h5 := potl_re (z' := z') (z'' := z'') (w' := w') b0 hx
    have h6 : (|imPart z' T| + |rePart z' T|) * ‖w' T‖ ≤ η / 2 * spread (posHalf P) (negHalf P) a T := by
      calc _ ≤ (K + 2) * (η / (2 * (K + 2)) * spread (posHalf P) (negHalf P) a T) :=
            mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    have h7 : |half z w T * imPart z'' T / 2 * x ^ 2| ≤
        η / 2 * spread (posHalf P) (negHalf P) a T := by
      have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
      rw [abs_mul, abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg x), abs_of_pos b0]
      calc _ ≤ B * (η / B * spread (posHalf P) (negHalf P) a T) / 2 * 1 := by
            have : |imPart z'' T| ≤ η / B * spread (posHalf P) (negHalf P) a T := h2
            gcongr
        _ = _ := by field_simp
    rw [abs_le] at h5 h7 ⊢
    constructor <;> linarith [h5.1, h5.2, h7.1, h7.2]

/-- The second moment of a mode. -/
theorem int_sq_mode {j : ℕ} (hj : 1 ≤ j) :
    ∫ x in (-1 : ℝ)..1, x ^ 2 * mode j x ^ 2 = 1 / 3 - 1 / (2 * freq j ^ 2) := by
  have hf : freq j ≠ 0 := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    unfold freq; positivity
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6 - (x ^ 2 * Real.sin (2 * (j * angle x)) /
      (4 * freq j) + x * Real.cos (2 * (j * angle x)) / (4 * freq j ^ 2) -
        Real.sin (2 * (j * angle x)) / (8 * freq j ^ 3))) (x ^ 2 * mode j x ^ 2) x := by
    have h1 := (hasDerivAt_angle j x).const_mul 2
    have h2 := hasDerivAt_id x
    have h3 := ((h2.pow 3).div_const 6).sub (((((h2.pow 2).mul h1.sin).div_const (4 * freq j)).add
      ((h2.mul h1.cos).div_const (4 * freq j ^ 2))).sub (h1.sin.div_const (8 * freq j ^ 3)))
    refine h3.congr_deriv ?_
    rw [mode, Real.sin_sq_eq_half_sub]
    simp only [id, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hm := continuous_mode j
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have e0 : 2 * ((j : ℝ) * angle 1) = j * (2 * Real.pi) := by unfold angle; ring
  have e1 : Real.sin (2 * (j * angle 1)) = 0 := by
    have : 2 * ((j : ℝ) * angle 1) = ((2 * j : ℕ) : ℝ) * Real.pi := by rw [e0]; push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have e2 : Real.cos (2 * (j * angle 1)) = 1 := by rw [e0, Real.cos_nat_mul_two_pi]
  have e3 : angle (-1) = 0 := by simp [angle]
  simp only [e1, e2, e3, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-- **The rate of the winning component on the segment.** -/
theorem Fine.rate (h : Fine P a l z z' z'' w w' C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') (hv : Slow (spread (posHalf P) (negHalf P) a))
    {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} (hf : Dens μ f K₁)
    (h0 : ∀ T, T₀ < T → tr μ f T (z T + w T) = 0) {j : ℕ} (hj : 1 ≤ j)
    (hs : ∀ᶠ T in atTop, 0 < size (wave μ f z z' w) T)
    (hwin : Tendsto (fun T ↦ ‖coef (wave μ f z z' w T) j‖ ^ 2 / size (wave μ f z z' w) T) atTop (𝓝 1)) :
    ∃ c D, 0 < c ∧ 0 < D ∧ ∀ᶠ T in atTop, ∃ m,
      HasDerivAt (fun T ↦ Real.log ‖coef (wave μ f z z' w T) j‖) m T ∧
      |m - (heatK z w T * freq j ^ 2 + rate₀ z z' w T -
        half z w T * imPart z'' T / 2 * (1 / 3 - 1 / (2 * freq j ^ 2)))| ≤
        D * (spread (posHalf P) (negHalf P) a T ^ 2 + Real.exp (-(c * T))) := by
  have hK := hP.pos
  have hh := height_pos l
  obtain ⟨V', Vx, Vxx, Γ, κ₀, C₁, T₁, hT₁, ht⟩ := h.tame hP hB hv hf h0 hj hs hwin
  obtain ⟨D, hD, h1⟩ := ht.rate
  obtain ⟨c, D₂, hc, hD₂, h2⟩ := h.corr
  obtain ⟨S₁, hS₁, hgeo⟩ := h.track.geometry hP hB
  obtain ⟨D₁, S₂, hD₁, hS₂, hco, -⟩ := h.track.coefs hP hB
  have lim : Tendsto (fun T ↦ D₁ * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using hv.lim.const_mul D₁
  have hfj := freq_nonneg j
  set B := 4 * K / height l with hBd
  have hB0 : 0 < B := by positivity
  set D₃ := 2 * (freq j + 1) * (2 * D₂ * B) + 2 * (K + 2) * D₂ with hD₃
  have hD₃0 : 0 ≤ D₃ := by positivity
  refine ⟨c, D + D₃, hc, by positivity, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop S₁, eventually_ge_atTop S₂, eventually_gt_atTop T₁,
    lim.eventually (gt_mem_nhds one_pos)] with T ⟨m, h3, h4⟩ ⟨_, h5⟩ h6 h7 h8 h9
  refine ⟨m, h3, ?_⟩
  have bl := (hgeo T h6).2.2.1
  have b0 : 0 < half z w T := lt_of_lt_of_le (by positivity) bl
  obtain ⟨-, k1, k2, -⟩ := hco T h7
  have hE := Real.exp_pos (-(c * T))
  set E := Real.exp (-(c * T)) with hEd
  have i1 : 1 / half z w T ≤ B := by
    rw [hBd, div_le_div_iff₀ b0 hh]
    rw [div_le_iff₀ (by positivity)] at bl
    linarith
  have r0 : 0 ≤ 1 / half z w T := by positivity
  -- the first order coefficients
  have t1 : |lag₁ z z' w w' T| + |lag₂ z z' w w' T| ≤ 2 * D₂ * B * E := by
    have q1 : lag₁ z z' w w' T = (w' T).im * (1 / half z w T) := by
      rw [lag₁, lag, half', imPart, Complex.add_im]; ring
    have q2 : lag₂ z z' w w' T = (w' T).re * (1 / half z w T) := by
      rw [lag₂, lag, mid', rePart, Complex.add_re]; ring
    rw [q1, q2, abs_mul, abs_mul, abs_of_nonneg r0, ← add_mul]
    have q3 : |(w' T).im| + |(w' T).re| ≤ 2 * (D₂ * E) := by
      linarith [Complex.abs_im_le_norm (w' T), Complex.abs_re_le_norm (w' T)]
    calc _ ≤ 2 * (D₂ * E) * B := mul_le_mul q3 i1 r0 (by positivity)
      _ = _ := by ring
  -- the integral of the potential
  have hp := ht.flow.cont_p T h8
  have hm := continuous_mode j
  have hpr : Continuous fun x ↦ (potl z z' z'' w w' T x).re := Complex.continuous_re.comp hp
  have t2 : |(∫ x in (-1 : ℝ)..1, mode j x ^ 2 * (potl z z' z'' w w' T x).re) +
      half z w T * imPart z'' T / 2 * (1 / 3 - 1 / (2 * freq j ^ 2))| ≤ 2 * (K + 2) * D₂ * E := by
    have e : (∫ x in (-1 : ℝ)..1, mode j x ^ 2 * (potl z z' z'' w w' T x).re) +
        half z w T * imPart z'' T / 2 * (1 / 3 - 1 / (2 * freq j ^ 2)) =
        ∫ x in (-1 : ℝ)..1, mode j x ^ 2 * ((potl z z' z'' w w' T x).re +
          half z w T * imPart z'' T / 2 * x ^ 2) := by
      rw [← int_sq_mode hj, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [e, ← Real.norm_eq_abs]
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := (K + 2) * (D₂ * E)) (f := fun x ↦ mode j x ^ 2 * ((potl z z' z'' w w' T x).re +
          half z w T * imPart z'' T / 2 * x ^ 2)) fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        have q1 := potl_re (z' := z') (z'' := z'') (w' := w') b0 (Ioc_subset_Icc_self hx)
        have q2 : mode j x ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_mode_le j x)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (mode j x))]
        refine (mul_le_of_le_one_left (abs_nonneg _) q2).trans (q1.trans ?_)
        exact mul_le_mul (by linarith) h5 (norm_nonneg _) (by positivity)
    refine q.trans (le_of_eq ?_)
    rw [show (1 : ℝ) - -1 = 2 by norm_num, abs_two]
    ring
  have t3 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 2 * (freq j + 1))
  have e1 : (D + D₃) * (spread (posHalf P) (negHalf P) a T ^ 2 + E) =
      D * spread (posHalf P) (negHalf P) a T ^ 2 + D * E +
        D₃ * spread (posHalf P) (negHalf P) a T ^ 2 + D₃ * E := by ring
  have e2 : D₃ * E = 2 * (freq j + 1) * (2 * D₂ * B * E) + 2 * (K + 2) * D₂ * E := by rw [hD₃]; ring
  have p1 : 0 ≤ D * E := by positivity
  have p2 : 0 ≤ D₃ * spread (posHalf P) (negHalf P) a T ^ 2 := by positivity
  rw [e1, e2]
  rw [abs_le] at h4 t2 ⊢
  constructor <;> linarith [h4.1, h4.2, t2.1, t2.2]

end MMSE.Two
