import Two.Close

/-! Two common indices: the parameters of the two laws differ by at most the variances, and the
shifts by a quantity that tends to zero and is integrable against `dT / T`. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The weighted tail of an integrable rate. -/
theorem exists_tail {v : ℝ → ℝ} {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (h0 : ∀ T, T₀ < T → 0 ≤ v T)
    (hc : ContinuousOn v (Ioi T₀)) (hi : IntegrableOn v (Ioi T₀)) : ∃ u : ℝ → ℝ,
      (∀ T, T₀ < T → HasDerivAt u (-(v T / T)) T) ∧ (∀ T, T₀ < T → 0 ≤ u T) ∧
        Tendsto (fun T ↦ T * u T) atTop (𝓝 0) ∧ Summed u T₀ := by
  set f : ℝ → ℝ := fun T ↦ v T / T with hf
  have hpos (T : ℝ) (hT : T₀ < T) : 0 < T := by linarith
  have hfc : ContinuousOn f (Ioi T₀) := hc.div continuousOn_id fun T hT ↦ (hpos T hT).ne'
  have hfv (T : ℝ) (hT : T₀ < T) : 0 ≤ f T ∧ f T ≤ v T :=
    ⟨div_nonneg (h0 T hT) (hpos T hT).le,
      div_le_self (h0 T hT) (by linarith)⟩
  have hfi : IntegrableOn f (Ioi T₀) := by
    refine Integrable.mono' hi (hfc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    rw [Real.norm_of_nonneg (hfv T hT).1]
    exact (hfv T hT).2
  -- tails and primitives
  have split {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi T₀)) {T : ℝ} (hT : T₀ < T) :
      ∫ t in Ioi T, g t = (∫ t in Ioi T₀, g t) - ∫ t in T₀..T, g t := by
    have := intervalIntegral.integral_interval_add_Ioi hg (hg.mono_set (Ioi_subset_Ioi hT.le))
    linarith
  have prim {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi T₀)) (hgc : ContinuousOn g (Ioi T₀)) {T : ℝ}
      (hT : T₀ < T) : HasDerivAt (fun T ↦ ∫ t in T₀..T, g t) (g T) T := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hgc.continuousAt (Ioi_mem_nhds hT))
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact hg.mono_set Ioc_subset_Ioi_self
    · exact hgc.stronglyMeasurableAtFilter isOpen_Ioi T hT
  have hu (T : ℝ) (hT : T₀ < T) : HasDerivAt (fun T ↦ ∫ t in Ioi T, f t) (-(v T / T)) T := by
    refine ((prim hfi hfc hT).const_sub (∫ t in Ioi T₀, f t)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hT] with t ht using split hfi ht
  have hu0 (T : ℝ) (hT : T₀ < T) : 0 ≤ ∫ t in Ioi T, f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ (hfv t (hT.trans ht)).1
  have hle (T : ℝ) (hT : T₀ < T) : T * ∫ t in Ioi T, f t ≤ ∫ t in Ioi T, v t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hfi.mono_set (Ioi_subset_Ioi hT.le)).const_mul T)
      (hi.mono_set (Ioi_subset_Ioi hT.le)) measurableSet_Ioi fun t ht ↦ ?_
    have h1 : T < t := ht
    have h2 := (hfv t (hT.trans ht)).1
    calc T * f t ≤ t * f t := mul_le_mul_of_nonneg_right h1.le h2
      _ = v t := by rw [hf]; field_simp [(hpos t (hT.trans ht)).ne']
  have hV : Tendsto (fun T ↦ ∫ t in Ioi T, v t) atTop (𝓝 0) := by
    have h1 := (intervalIntegral_tendsto_integral_Ioi T₀ hi tendsto_id).const_sub
      (∫ t in Ioi T₀, v t)
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop T₀] with T hT using (split hi hT).symm
  refine ⟨fun T ↦ ∫ t in Ioi T, f t, hu, hu0, ?_, ?_⟩
  · refine squeeze_zero' ?_ ?_ hV
    · filter_upwards [eventually_gt_atTop T₀] with T hT using mul_nonneg (hpos T hT).le (hu0 T hT)
    · filter_upwards [eventually_gt_atTop T₀] with T hT using hle T hT
  · refine ⟨fun T ↦ T * (∫ t in Ioi T, f t) + ∫ t in T₀..T, v t, ∫ t in Ioi T₀, v t,
      fun T hT ↦ ⟨?_, ?_⟩⟩
    · refine (((hasDerivAt_id T).mul (hu T hT)).add (prim hi hc hT)).congr_deriv ?_
      have := (hpos T hT).ne'
      simp only [id_eq]
      field_simp
      ring
    · have h1 := split hi hT
      have h2 := hle T hT
      have h3 := mul_nonneg (hpos T hT).le (hu0 T hT)
      have h4 : 0 ≤ ∫ t in T₀..T, v t := by
        rw [intervalIntegral.integral_of_le hT.le]
        exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ h0 t ht.1
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- The sum of the variances of the two laws. -/
def total (P R : Measure ℝ) (a b : ℝ → ℝ) (T : ℝ) : ℝ :=
  spread (posHalf P) (negHalf P) a T + spread (posHalf R) (negHalf R) b T

variable {P R : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure R] {K : ℝ} {a a' b b' : ℝ → ℝ}
  {z y z₁ y₁ : ℝ → ℂ} {j l : ℤ} {C T₁ : ℝ}

theorem height_ne (j : ℤ) : height j ≠ 0 := by
  rw [height]
  refine mul_ne_zero (fun h ↦ ?_) pi_ne_zero
  have h1 : (2 * j + 1 : ℝ) = 0 := by linarith
  have h2 : (2 * j + 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

set_option maxHeartbeats 1000000 in
/-- **The parameters of the two laws are close.** -/
theorem params_close (hP : Ends P K) (hR : Ends R K)
    (h : Balance (posHalf P) (negHalf P) K 0 a a') (h' : Balance (posHalf R) (negHalf R) K 0 b b')
    (hjl : height j ^ 2 ≠ height l ^ 2) (hz : Follows P a z j C T₁) (hy : Follows R b y j C T₁)
    (hw : ∀ T, T₁ ≤ T → weight P T (z T) = weight R T (y T)) (hz₁ : Follows P a z₁ l C T₁)
    (hy₁ : Follows R b y₁ l C T₁) (hw₁ : ∀ T, T₁ ≤ T → weight P T (z₁ T) = weight R T (y₁ T)) :
    ∃ C' T₂, 0 ≤ C' ∧ ∀ T, T₂ ≤ T →
      |halfGap (posHalf P) (negHalf P) a T - halfGap (posHalf R) (negHalf R) b T| ≤
        C' * total P R a b T ∧
      |Balance.slope (posHalf P) (negHalf P) a T - Balance.slope (posHalf R) (negHalf R) b T| ≤
        C' * total P R a b T ∧
      |log (bigB (posHalf P) (negHalf P) a T) - log (bigB (posHalf R) (negHalf R) b T)| ≤
        C' * total P R a b T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have := hR.halves.neZero_right
  have := hR.halves.neZero_left
  have hK := h.pos
  obtain ⟨C₁, S₁, hC₁, e1⟩ := expo_close hP hR h h' hz hy hw
  obtain ⟨C₂, S₂, hC₂, e2⟩ := expo_close hP hR h h' hz₁ hy₁ hw₁
  obtain ⟨C₃, S₃, hC₃, -, -, r1⟩ := rates h
  obtain ⟨C₄, S₄, hC₄, -, -, r2⟩ := rates h'
  obtain ⟨C₅, S₅, hC₅, -, n1⟩ := spread_next h
  obtain ⟨C₆, S₆, hC₆, -, n2⟩ := spread_next h'
  set k := halfGap (posHalf P) (negHalf P) a with hk
  set g := halfGap (posHalf R) (negHalf R) b with hg
  set δ := Balance.slope (posHalf P) (negHalf P) a with hδ
  set γ := Balance.slope (posHalf R) (negHalf R) b with hγ
  set A := fun T ↦ log (bigB (posHalf P) (negHalf P) a T) with hA
  set B := fun T ↦ log (bigB (posHalf R) (negHalf R) b T) with hB
  set v := spread (posHalf P) (negHalf P) a with hv
  set w := spread (posHalf R) (negHalf R) b with hw'
  have hv0 (T : ℝ) : 0 ≤ v T := h.spread_nonneg T
  have hw0 (T : ℝ) : 0 ≤ w T := h'.spread_nonneg T
  have htot (T : ℝ) : total P R a b T = v T + w T := rfl
  have t1 := h.tendsto_slope.div h.tendsto_halfGap hK.ne'
  have t2 := h'.tendsto_slope.div h'.tendsto_halfGap hK.ne'
  rw [zero_div] at t1 t2
  obtain ⟨S₇, hS₇⟩ := eventually_atTop.mp
    ((t1.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))).and
      (t2.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))))
  set qj := height j ^ 2 with hqj
  set ql := height l ^ 2 with hql
  have hq0 : 0 < |ql - qj| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hjl))
  have hhj : 0 < |height j| := abs_pos.mpr (height_ne j)
  have hqj0 : 0 ≤ qj := by positivity
  have hql0 : 0 ≤ ql := by positivity
  -- sizes and ratios
  set D₁ := (ql * C₁ + qj * C₂) / |ql - qj| with hD₁
  set D₂ := C₁ / |height j| with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  set S := max (max (max S₁ S₂) (max S₃ S₄)) (max (max S₅ S₆) S₇) with hS
  have le1 {T : ℝ} (hT : S ≤ T) : S₁ ≤ T ∧ S₂ ≤ T ∧ S₃ ≤ T ∧ S₄ ≤ T ∧ S₅ ≤ T ∧ S₆ ≤ T ∧ S₇ ≤ T := by
    simp only [hS, max_le_iff] at hT
    tauto
  have sizes (T : ℝ) (hT : S ≤ T) : |A T - B T| ≤ D₁ * (v T + w T) := by
    obtain ⟨i1, i2, -⟩ := le1 hT
    have b1 := (Complex.abs_re_le_norm _).trans (e1 T i1)
    have b2 := (Complex.abs_re_le_norm _).trans (e2 T i2)
    rw [Complex.sub_re, expo_re, expo_re] at b1 b2
    set x := 1 / (2 * T * halfGap (posHalf P) (negHalf P) a T ^ 2)
    set x' := 1 / (2 * T * halfGap (posHalf R) (negHalf R) b T ^ 2)
    have e3 : (A T - B T) * (ql - qj) = ql * (A T - qj * x - (B T - qj * x')) -
        qj * (A T - ql * x - (B T - ql * x')) := by ring
    have b3 : |A T - B T| * |ql - qj| ≤ (ql * C₁ + qj * C₂) * (v T + w T) := by
      rw [← abs_mul, e3]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hql0, abs_of_nonneg hqj0]
      have c1 := mul_le_mul_of_nonneg_left b1 hql0
      have c2 := mul_le_mul_of_nonneg_left b2 hqj0
      linarith
    rw [hD₁, div_mul_eq_mul_div, le_div_iff₀ hq0]
    exact b3
  have ratios (T : ℝ) (hT : S ≤ T) : |δ T / k T - γ T / g T| ≤ D₂ * (v T + w T) := by
    obtain ⟨i1, -⟩ := le1 hT
    have b1 := (Complex.abs_im_le_norm _).trans (e1 T i1)
    rw [Complex.sub_im, expo_im, expo_im, ← mul_sub, abs_mul] at b1
    rw [hD₂, div_mul_eq_mul_div, le_div_iff₀ hhj, mul_comm]
    exact b1
  -- the derivatives
  choose! k' hk' using fun T (hT : S₃ ≤ T) ↦ (r1 T hT).2.2.1
  choose! A' hA' using fun T (hT : S₃ ≤ T) ↦ (r1 T hT).2.2.2.1
  choose! g' hg' using fun T (hT : S₄ ≤ T) ↦ (r2 T hT).2.2.1
  choose! B' hB' using fun T (hT : S₄ ≤ T) ↦ (r2 T hT).2.2.2.1
  set E := 1 + D₁ + (C₃ + C₄ + 2 * K ^ 2 * D₂) + 4 * K * (C₃ + C₄) + (C₅ + C₆) with hE
  have hE1 : 1 ≤ E := by
    have : 0 ≤ D₁ + (C₃ + C₄ + 2 * K ^ 2 * D₂) + 4 * K * (C₃ + C₄) + (C₅ + C₆) := by positivity
    linarith
  have up {c x : ℝ} (hx : 0 ≤ x) (hc : c ≤ E) : c * x ≤ E * x := mul_le_mul_of_nonneg_right hc hx
  have hvw (T : ℝ) : 0 ≤ v T + w T := add_nonneg (hv0 T) (hw0 T)
  have key := seen (L := fun T ↦ A T - B T) (L' := fun T ↦ A' T - B' T)
    (Q := fun T ↦ k T ^ 2 - g T ^ 2) (Q' := fun T ↦ 2 * k T * k' T - 2 * g T * g' T)
    (ρ := fun T ↦ 1 - (δ T / k T) ^ 2) (v := fun T ↦ v T + w T) (T₁ := S) hE1
    (fun T hT ↦ (hA' T (le1 hT).2.2.1).1.sub (hB' T (le1 hT).2.2.2.1).1)
    (fun T hT ↦ by
      refine (((hk' T (le1 hT).2.2.1).1.pow 2).sub ((hg' T (le1 hT).2.2.2.1).1.pow 2)).congr_deriv ?_
      push_cast
      ring)
    (fun T hT ↦ by
      obtain ⟨-, -, i3, i4, -, -, i7⟩ := le1 hT
      have b1 := (hA' T i3).2
      have b2 := (hB' T i4).2
      have b3 := ratios T hT
      obtain ⟨c1, c2⟩ := hS₇ T i7
      have hk0 : 0 < k T := by linarith [(r1 T i3).1]
      have hg0 : 0 < g T := by linarith [(r2 T i4).1]
      have hg2 : g T ^ 2 ≤ 4 * K ^ 2 := by nlinarith [(r2 T i4).2.1]
      set r := δ T / k T with hr
      set s := γ T / g T with hs
      have d1 : δ T = r * k T := by rw [hr]; field_simp
      have d2 : γ T = s * g T := by rw [hs]; field_simp
      have b4 : |g T ^ 2 * (s ^ 2 - r ^ 2) / 2| ≤ 2 * K ^ 2 * D₂ * (v T + w T) := by
        have f1 : |s + r| ≤ 1 := (abs_add_le _ _).trans (by
          have : |r| < 1 / 2 := c1
          have : |s| < 1 / 2 := c2
          linarith)
        have f2 : |s ^ 2 - r ^ 2| ≤ D₂ * (v T + w T) := by
          rw [show s ^ 2 - r ^ 2 = (s - r) * (s + r) by ring, abs_mul, abs_sub_comm s r]
          exact (mul_le_of_le_one_right (abs_nonneg _) f1).trans b3
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (g T)), abs_two]
        have f3 := mul_le_mul hg2 f2 (abs_nonneg _) (by positivity)
        linarith
      have e3 : A' T - B' T - (1 - r ^ 2) * (k T ^ 2 - g T ^ 2) / 2 =
          (A' T - (k T ^ 2 - δ T ^ 2) / 2) - (B' T - (g T ^ 2 - γ T ^ 2) / 2) +
            g T ^ 2 * (s ^ 2 - r ^ 2) / 2 := by
        rw [d1, d2]; ring
      change |A' T - B' T - (1 - r ^ 2) * (k T ^ 2 - g T ^ 2) / 2| ≤ E * (v T + w T)
      rw [e3]
      have f4 := abs_add_le ((A' T - (k T ^ 2 - δ T ^ 2) / 2) - (B' T - (g T ^ 2 - γ T ^ 2) / 2))
        (g T ^ 2 * (s ^ 2 - r ^ 2) / 2)
      have f5 := abs_sub (A' T - (k T ^ 2 - δ T ^ 2) / 2) (B' T - (g T ^ 2 - γ T ^ 2) / 2)
      have f6 : (C₃ + C₄ + 2 * K ^ 2 * D₂) * (v T + w T) ≤ E * (v T + w T) := up (hvw T) (by
        have : 0 ≤ 1 + D₁ + 4 * K * (C₃ + C₄) + (C₅ + C₆) := by positivity
        linarith)
      have f7 := mul_nonneg hC₃ (hw0 T)
      have f8 := mul_nonneg hC₄ (hv0 T)
      linarith)
    (fun T hT ↦ by
      obtain ⟨-, -, i3, i4, -⟩ := le1 hT
      have b1 := (hk' T i3).2
      have b2 := (hg' T i4).2
      have hk0 : 0 ≤ k T := by linarith [(r1 T i3).1]
      have hg0 : 0 ≤ g T := by linarith [(r2 T i4).1]
      change |2 * k T * k' T - 2 * g T * g' T| ≤ E * (v T + w T)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (2 * k T), abs_mul (2 * g T), abs_of_nonneg (by positivity : 0 ≤ 2 * k T),
        abs_of_nonneg (by positivity : 0 ≤ 2 * g T)]
      have c1 := mul_le_mul (by linarith [(r1 T i3).2.1] : 2 * k T ≤ 4 * K) b1 (abs_nonneg _)
        (by positivity)
      have c2 := mul_le_mul (by linarith [(r2 T i4).2.1] : 2 * g T ≤ 4 * K) b2 (abs_nonneg _)
        (by positivity)
      have f6 : (4 * K * (C₃ + C₄)) * (v T + w T) ≤ E * (v T + w T) := up (hvw T) (by
        have : 0 ≤ 1 + D₁ + (C₃ + C₄ + 2 * K ^ 2 * D₂) + (C₅ + C₆) := by positivity
        linarith)
      have f7 := mul_nonneg (mul_nonneg hK.le hC₃) (hw0 T)
      have f8 := mul_nonneg (mul_nonneg hK.le hC₄) (hv0 T)
      linarith)
    (fun T hT ↦ by
      have c1 := abs_lt.mp (hS₇ T (le1 hT).2.2.2.2.2.2).1
      change 1 / 2 ≤ 1 - (δ T / k T) ^ 2 ∧ 1 - (δ T / k T) ^ 2 ≤ 1
      change -(1 / 2) < δ T / k T ∧ δ T / k T < 1 / 2 at c1
      constructor <;> nlinarith)
    (fun T hT ↦ (sizes T hT).trans (up (hvw T) (by
      have : 0 ≤ 1 + (C₃ + C₄ + 2 * K ^ 2 * D₂) + 4 * K * (C₃ + C₄) + (C₅ + C₆) := by positivity
      linarith)))
    (fun T _ ↦ hvw T)
    (fun T hT s hs ↦ by
      obtain ⟨-, -, -, -, i5, i6, -⟩ := le1 hT
      have b1 := n1 T i5 s hs
      have b2 := n2 T i6 s hs
      have f6 : (C₅ + C₆) * (v T + w T) ≤ E * (v T + w T) := up (hvw T) (by
        have : 0 ≤ 1 + D₁ + (C₃ + C₄ + 2 * K ^ 2 * D₂) + 4 * K * (C₃ + C₄) := by positivity
        linarith)
      have f7 := mul_nonneg hC₅ (hw0 T)
      have f8 := mul_nonneg hC₆ (hv0 T)
      change v s + w s ≤ E * (v T + w T)
      linarith)
  set F := 14 * (E * E) / K with hF
  have hF0 : 0 ≤ F := by positivity
  refine ⟨F + (F + 2 * K * D₂) + D₁, S, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨-, -, i3, i4, -, -, i7⟩ := le1 hT
  have hx := hvw T
  rw [htot]
  have hk0 : K / 2 ≤ k T := (r1 T i3).1
  have hg0 : K / 2 ≤ g T := (r2 T i4).1
  have hg1 : g T ≤ 2 * K := (r2 T i4).2.1
  have b1 : |k T - g T| ≤ F * (v T + w T) := by
    have c1 : |k T ^ 2 - g T ^ 2| ≤ 14 * (E * E) * (v T + w T) := key T hT
    rw [hF, div_mul_eq_mul_div, le_div_iff₀ hK]
    refine le_trans ?_ c1
    rw [show k T ^ 2 - g T ^ 2 = (k T - g T) * (k T + g T) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ k T + g T)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have x1 : 0 ≤ F * (v T + w T) := mul_nonneg hF0 hx
  have x2 : 0 ≤ D₁ * (v T + w T) := mul_nonneg hD₁0 hx
  have x3 : 0 ≤ 2 * K * D₂ * (v T + w T) := mul_nonneg (by positivity) hx
  refine ⟨by linarith, ?_, (sizes T hT).trans (by linarith)⟩
  have b2 := ratios T hT
  have c1 : |δ T / k T| < 1 / 2 := (hS₇ T i7).1
  have hk1 : 0 < k T := by linarith
  have hg2 : 0 < g T := by linarith
  have e3 : δ T - γ T = δ T / k T * (k T - g T) + g T * (δ T / k T - γ T / g T) := by
    field_simp
    ring
  have b3 : |δ T - γ T| ≤ F * (v T + w T) + 2 * K * D₂ * (v T + w T) := by
    rw [e3]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans b1
    · rw [abs_mul, abs_of_pos hg2, mul_assoc (2 * K)]
      exact mul_le_mul hg1 b2 (abs_nonneg _) (by positivity)
  linarith

/-- **The shifts of the two laws are close.** -/
theorem shift_close (hP : Ends P K) (hR : Ends R K)
    (h : Balance (posHalf P) (negHalf P) K 0 a a') (h' : Balance (posHalf R) (negHalf R) K 0 b b')
    {C' T₂ : ℝ} (hC' : 0 ≤ C') (hδ : ∀ T, T₂ ≤ T → |Balance.slope (posHalf P) (negHalf P) a T -
      Balance.slope (posHalf R) (negHalf R) b T| ≤ C' * total P R a b T) :
    ∃ (u : ℝ → ℝ) (T₃ : ℝ), 1 ≤ T₃ ∧ (∀ T, T₃ < T → 0 ≤ u T ∧ |a T - b T| ≤ T * u T) ∧
      Tendsto (fun T ↦ T * u T) atTop (𝓝 0) ∧ Summed u T₃ ∧ ContinuousOn u (Ioi T₃) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have := hR.halves.neZero_right
  have := hR.halves.neZero_left
  obtain ⟨C₃, S₃, hC₃, s1, s2, r1⟩ := rates h
  obtain ⟨C₄, S₄, hC₄, -, -, r2⟩ := rates h'
  obtain ⟨S₅, hS₅, i1⟩ := h.integrable_spread
  obtain ⟨S₆, hS₆, i2⟩ := h'.integrable_spread
  set v := total P R a b with hv
  have hv0 (T : ℝ) : 0 ≤ v T := add_nonneg (h.spread_nonneg T) (h'.spread_nonneg T)
  set S := max (max (max S₃ S₄) (max S₅ S₆)) T₂ with hS
  have le1 {T : ℝ} (hT : S < T) : S₃ ≤ T ∧ S₄ ≤ T ∧ T₂ ≤ T := by
    simp only [hS, max_lt_iff] at hT
    exact ⟨hT.1.1.1.le, hT.1.1.2.le, hT.2.le⟩
  have hS1 : 1 ≤ S := s2.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hc : ContinuousOn v (Ioi S) := (h.continuousOn_spread.add h'.continuousOn_spread).mono
    (Ioi_subset_Ioi (by linarith))
  have hi : IntegrableOn v (Ioi S) := by
    refine (i1.mono_set fun T hT ↦ ?_).add (i2.mono_set fun T hT ↦ ?_)
    · have h1 : S < T := hT
      simp only [hS, max_lt_iff] at h1
      exact h1.1.2.1.le
    · have h1 : S < T := hT
      simp only [hS, max_lt_iff] at h1
      exact h1.1.2.2.le
  obtain ⟨u, u1, u2, u3, u4⟩ := exists_tail hS1 (fun T _ ↦ hv0 T) hc hi
  set E := C' + C₃ + C₄ with hE
  have hE0 : 0 ≤ E := by positivity
  choose! f hf using fun T (hT : S₃ ≤ T) ↦ (r1 T hT).2.2.2.2
  choose! g hg using fun T (hT : S₄ ≤ T) ↦ (r2 T hT).2.2.2.2
  have hd (T : ℝ) (hT : S < T) : HasDerivAt (fun T ↦ a T / T - b T / T) (f T - g T) T ∧
      |f T - g T| ≤ E * (v T / T) := by
    obtain ⟨j1, j2, j3⟩ := le1 hT
    have hT0 : 0 < T := by linarith
    refine ⟨(hf T j1).1.sub (hg T j2).1, ?_⟩
    have b1 := (hf T j1).2
    have b2 := (hg T j2).2
    have b3 := hδ T j3
    set x := Balance.slope (posHalf P) (negHalf P) a T
    set x' := Balance.slope (posHalf R) (negHalf R) b T
    have e1 : f T - g T = (f T + x / T) - (g T + x' / T) - (x - x') / T := by ring
    have b4 : |(x - x') / T| ≤ C' * v T / T := by
      rw [abs_div, abs_of_pos hT0]; exact div_le_div_of_nonneg_right b3 hT0.le
    have b5 := abs_sub ((f T + x / T) - (g T + x' / T)) ((x - x') / T)
    have b6 := abs_sub (f T + x / T) (g T + x' / T)
    have b7 : C₃ * spread (posHalf P) (negHalf P) a T / T ≤ C₃ * v T / T := by
      have : spread (posHalf P) (negHalf P) a T ≤ v T := le_add_of_nonneg_right (h'.spread_nonneg T)
      gcongr
    have b8 : C₄ * spread (posHalf R) (negHalf R) b T / T ≤ C₄ * v T / T := by
      have : spread (posHalf R) (negHalf R) b T ≤ v T := le_add_of_nonneg_left (h.spread_nonneg T)
      gcongr
    have e2 : E * (v T / T) = C' * v T / T + C₃ * v T / T + C₄ * v T / T := by rw [hE]; ring
    rw [e1, e2]
    linarith
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 := u3.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
  have hl : Tendsto (fun T ↦ a T / T - b T / T) atTop (𝓝 0) := by
    simpa using h.tendsto_shift_div.sub h'.tendsto_shift_div
  -- a function with nonnegative derivative and limit zero is nonpositive
  have neg_of {G G' : ℝ → ℝ} (h1 : ∀ T, S < T → HasDerivAt G (G' T) T)
      (h2 : ∀ T, S < T → 0 ≤ G' T) (h3 : Tendsto G atTop (𝓝 0)) (T : ℝ) (hT : S < T) : G T ≤ 0 := by
    have hm : MonotoneOn G (Ici T) := monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht ↦ (h1 t (hT.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h1 t (hT.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have := hT.trans_le (interior_subset ht)
        rw [(h1 t this).deriv]; exact h2 t this)
    refine ge_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop T] with t ht using hm (mem_Ici.mpr le_rfl) ht ht
  have hEu : Tendsto (fun T ↦ E * u T) atTop (𝓝 0) := by simpa using hu0.const_mul E
  refine ⟨fun T ↦ E * u T, S, hS1, fun T hT ↦ ⟨mul_nonneg hE0 (u2 T hT), ?_⟩, ?_, u4.const_mul E,
    fun T hT ↦ ((u1 T hT).const_mul E).continuousAt.continuousWithinAt⟩
  · have hT0 : 0 < T := by linarith
    have g1 := neg_of (G := fun T ↦ a T / T - b T / T - E * u T)
      (fun t ht ↦ (hd t ht).1.sub ((u1 t ht).const_mul E))
      (fun t ht ↦ by have := (abs_le.mp (hd t ht).2).1; linarith) (by simpa using hl.sub hEu) T hT
    have g2 := neg_of (G := fun T ↦ -(a T / T - b T / T) - E * u T)
      (fun t ht ↦ (hd t ht).1.neg.sub ((u1 t ht).const_mul E))
      (fun t ht ↦ by have := (abs_le.mp (hd t ht).2).2; linarith)
      (by simpa using hl.neg.sub hEu) T hT
    have g3 : |a T / T - b T / T| ≤ E * u T := abs_le.mpr ⟨by linarith, by linarith⟩
    have e1 : a T - b T = T * (a T / T - b T / T) := by field_simp
    rw [e1, abs_mul, abs_of_pos hT0]
    exact mul_le_mul_of_nonneg_left g3 hT0.le
  · have h1 := u3.const_mul E
    rw [mul_zero] at h1
    exact h1.congr fun T ↦ by ring

end MMSE.Two
