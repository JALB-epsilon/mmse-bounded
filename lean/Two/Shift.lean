import Two.Compare

/-! The transform near the segment in units of its winning component: it is bounded, and it is almost
real at the heights of the comparison. Hence a small horizontal shift changes the mean only by a
small real part. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {l : ℕ}
  {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} {j : ℕ}

theorem freq_ge {j : ℕ} (hj : 1 ≤ j) : 1 ≤ freq j := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have := Real.pi_gt_three
  rw [freq]; nlinarith

/-- During one unit of time the winning component grows at most by a constant factor. -/
theorem Won.growth (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) : ∃ Q, 0 ≤ Q ∧
    ∀ᶠ T in atTop, Real.log ‖coef (wave μ f z z' w (T + 1)) j‖ ≤
      Real.log ‖coef (wave μ f z z' w T) j‖ + Q := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hC := h.fine.track.nonneg
  have hf := freq_ge h.index
  obtain ⟨c, D, hc, hD, hrate⟩ := h.fine.rate h.ends h.bal h.slow h.dens h.zero h.index h.size_pos h.wins
  obtain ⟨D₁, S₂, hD₁, hS₂, -, hco⟩ := h.fine.track.coefs h.ends h.bal
  obtain ⟨C₂, hC₂, hco⟩ := hco j
  set B := 4 * height l / K with hBd
  have hB0 : 0 < B := by positivity
  set Q := (freq j / height l) ^ 2 * (2 * K) ^ 2 / 2 + C₂ + B * C + 2 * D with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have ev : ∀ᶠ T in atTop, ∃ m, HasDerivAt (fun T ↦ Real.log ‖coef (wave μ f z z' w T) j‖) m T ∧
      m ≤ Q := by
    filter_upwards [hrate, h.geo one_pos, eventually_ge_atTop S₂, eventually_ge_atTop (0 : ℝ),
      eventually_gt_atTop T₀] with T ⟨m, h1, h2⟩ ⟨b1, b2, k1, k2, hv, hv1, _⟩ h3 h4 h5
    refine ⟨m, h1, ?_⟩
    have b0 : 0 < half z w T := lt_of_lt_of_le (by have := Real.pi_pos; positivity) b1
    set v := spread (posHalf P) (negHalf P) a T with hvd
    have q1 := (abs_le.mp (hco T h3)).2
    have q2 := (abs_le.mp h2).2
    have q3 : (freq j / height l) ^ 2 * halfGap (posHalf P) (negHalf P) a T ^ 2 ≤
        (freq j / height l) ^ 2 * (2 * K) ^ 2 := by
      have : 0 ≤ halfGap (posHalf P) (negHalf P) a T := by linarith
      gcongr
    have q4 : |half z w T * imPart z'' T / 2 * (1 / 3 - 1 / (2 * freq j ^ 2))| ≤ B * C := by
      have s1 : |imPart z'' T| ≤ C * 1 := (Complex.abs_im_le_norm _).trans
        ((h.fine.track.accel T h5).trans (mul_le_mul_of_nonneg_left hv1 hC))
      have s2 : |1 / 3 - 1 / (2 * freq j ^ 2)| ≤ 1 := by
        have : 1 / (2 * freq j ^ 2) ≤ 1 / 2 := by
          refine one_div_le_one_div_of_le two_pos ?_
          nlinarith
        have : 0 ≤ 1 / (2 * freq j ^ 2) := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_div, abs_mul, abs_two, abs_of_pos b0]
      calc _ ≤ B * (C * 1) / 2 * 1 := by gcongr
        _ ≤ _ := by have : 0 ≤ B * C := by positivity
                    linarith
    have q5 := (abs_le.mp q4).1
    have q6 : v ^ 2 ≤ 1 := pow_le_one₀ hv.le hv1
    have q7 : Real.exp (-(c * T)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := mul_nonneg hc.le h4; linarith
    have q8 : D * (v ^ 2 + Real.exp (-(c * T))) ≤ D * 2 := mul_le_mul_of_nonneg_left (by linarith) hD.le
    have q9 : C₂ * v ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hv1 hC₂
    have q10 := sq_nonneg (middle (posHalf P) (negHalf P) a T)
    rw [hQ]
    linarith
  obtain ⟨S, hS⟩ := eventually_atTop.mp ev
  choose! m hm using hS
  refine ⟨Q, hQ0, ?_⟩
  filter_upwards [eventually_ge_atTop S] with T hT
  have mono : MonotoneOn (fun t ↦ Q * t - Real.log ‖coef (wave μ f z z' w t) j‖) (Icc T (T + 1)) := by
    have hd (t : ℝ) (ht : t ∈ Icc T (T + 1)) : HasDerivAt
        (fun t ↦ Q * t - Real.log ‖coef (wave μ f z z' w t) j‖) (Q - m t) t := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Q * t) Q t := by simpa using (hasDerivAt_id t).const_mul Q
      exact h1.sub (hm t (hT.trans ht.1)).1
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ sub_nonneg.mpr (hm t (hT.trans (interior_subset ht).1)).2
  have := mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  beta_reduce at this
  linarith

/-- The scale of the neighborhood of the segment. -/
def nbhd (K : ℝ) : ℝ := Real.pi / (8 * K)

set_option maxHeartbeats 1000000 in
/-- **The transform near the segment is bounded by the winning component.** -/
theorem Won.near_bound (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) : ∃ C₄, 0 < C₄ ∧
    ∀ᶠ T in atTop, ∀ ζ : ℂ, |ζ.im| ≤ nbhd K / 2 → |ζ.re - mid z w T| ≤ nbhd K / 32 →
      ‖tilted P a μ f T ζ / coef (wave μ f z z' w T) j‖ ≤ C₄ := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hC := h.fine.track.nonneg
  have hπ := Real.pi_pos
  have t := h.fine.track
  obtain ⟨Q, hQ, hgr⟩ := h.growth
  obtain ⟨D, hD, hprof⟩ := h.profile
  obtain ⟨D₁, S₂, hD₁, hS₂, hco, -⟩ := t.coefs h.ends h.bal
  have hβ : 0 < nbhd K := by rw [nbhd]; positivity
  set β := nbhd K with hβd
  set B := 4 * height l / K with hBd
  have hB0 : 0 < B := by positivity
  have re {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
      HasDerivAt (fun T ↦ (f T).re) f'.re T := Flow.hasDerivAt_re hf
  have im {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
      HasDerivAt (fun T ↦ (f T).im) f'.im T := Flow.hasDerivAt_im hf
  have lim : Tendsto (fun T ↦ (D₁ + C + B * D₁) * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.slow.lim.const_mul _
  have good : ∀ᶠ T in atTop, T₀ < T ∧ S₂ ≤ T ∧ β ≤ half z w T ∧ half z w T ≤ B ∧
      (D₁ + C + B * D₁) * spread (posHalf P) (negHalf P) a T ≤ 1 ∧
      0 < spread (posHalf P) (negHalf P) a T ∧ |mid z w T - a T| ≤ 1 := by
    have lim2 : Tendsto (fun T ↦ (C + 1) * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
      simpa using h.slow.lim.const_mul _
    filter_upwards [h.geo one_pos, eventually_gt_atTop T₀, eventually_ge_atTop S₂,
      lim.eventually (gt_mem_nhds one_pos), lim2.eventually (gt_mem_nhds one_pos)]
      with T ⟨b1, b2, _, _, hv, _, _, g1, _, _⟩ h1 h2 h3 h4
    exact ⟨h1, h2, b1, b2, h3.le, hv, g1.trans h4.le⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp good
  have rates (t' : ℝ) (ht : S ≤ t') : |imPart z' t'| ≤ 1 ∧ |rePart z' t'| ≤ K + 1 ∧ ‖w' t'‖ ≤ 1 ∧
      half z w t' * |imPart z' t'| ≤ 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hS t' ht
    obtain ⟨-, k1, k2, -⟩ := hco t' h2
    set v := spread (posHalf P) (negHalf P) a t'
    have p1 : 0 ≤ D₁ * v := by positivity
    have p2 : 0 ≤ C * v := by positivity
    have p3 : 0 ≤ B * D₁ * v := by positivity
    refine ⟨by linarith, k2, (t.vel t' h1).trans (by linarith), ?_⟩
    calc _ ≤ B * (D₁ * v) := mul_le_mul h4 k1 (abs_nonneg _) hB0.le
      _ ≤ 1 := by linarith
  set X := K * (β / 32 + 1 + β / 2) with hX
  set Cs := (8 * B / β) ^ 2 * 8 * Real.exp (bendN β (K + 2) ^ 2 / 2) with hCs
  have hCs0 : 0 < Cs := by positivity
  set C₅ := Real.exp X ^ 2 * (Cs * (Real.exp 1 ^ 2 * (2 * Real.exp Q ^ 2))) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  have next : ∀ᶠ T in atTop, coef (wave μ f z z' w (T + 1)) j ≠ 0 ∧
      Continuous (wave μ f z z' w (T + 1)) ∧
      size (wave μ f z z' w) (T + 1) ≤ 2 * ‖coef (wave μ f z z' w (T + 1)) j‖ ^ 2 := by
    have := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually (hprof 1 one_pos)
    filter_upwards [this] with T hT using ⟨hT.1, hT.2.1, hT.2.2.1⟩
  refine ⟨C₅ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S, hprof 1 one_pos, next, hgr] with T hT ⟨h0, _⟩ ⟨n0, nc, ns⟩ g ζ h1 h2
  obtain ⟨hT0, -, b1, b2, -, -, hma⟩ := hS T hT
  have key := near_segment h.dens (A := mid z w) (A' := mid' z' w') (b := half z w) (b' := half' z' w')
    (T₀ := T₀) (T := T) (b₀ := β) (b₁ := B) (G := K + 2) (z := ζ) hT0
    (fun s hs ↦ re ((t.dz s hs).add (t.dw s hs))) (fun s hs ↦ im ((t.dz s hs).add (t.dw s hs)))
    (Complex.continuous_re.comp_continuousOn (t.cz'.add t.cw'))
    (Complex.continuous_im.comp_continuousOn (t.cz'.add t.cw'))
    (fun s hs ↦ by
      have e : (mid z w s : ℂ) + half z w s * Complex.I = z s + w s := Complex.re_add_im _
      rw [e]; exact h.zero s hs) hβ b2 (fun s hs ↦ by
      have hs' := hT.trans hs.1
      obtain ⟨r1, r2, r3, -⟩ := rates s hs'
      refine ⟨(hS s hs').2.2.1, ?_, ?_⟩
      · rw [mid', Complex.add_re]
        have q := (Complex.abs_re_le_norm (w' s)).trans r3
        have q' : |(z' s).re| ≤ K + 1 := r2
        exact (abs_add_le _ _).trans (by linarith)
      · rw [half', Complex.add_im]
        have q := (Complex.abs_im_le_norm (w' s)).trans r3
        have q' : |(z' s).im| ≤ 1 := r1
        exact (abs_add_le _ _).trans (by linarith)) h1 h2
  -- the energy on the segment at the later time
  have ene : ∫ x in (-1 : ℝ)..1, ‖tr μ f (T + 1) (arc (mid z w (T + 1)) (half z w (T + 1)) 0 x)‖ ^ 2 ≤
      Real.exp 1 ^ 2 * size (wave μ f z z' w) (T + 1) := by
    have hS1 : S ≤ T + 1 := by linarith
    obtain ⟨-, -, c1, -, -, -, -⟩ := hS (T + 1) hS1
    obtain ⟨-, -, -, r4⟩ := rates (T + 1) hS1
    have c0 : 0 < half z w (T + 1) := hβ.trans_le c1
    have ctr : Continuous fun x ↦ tr μ f (T + 1) (arc (mid z w (T + 1)) (half z w (T + 1)) 0 x) :=
      h.dens.continuous.comp (continuous_const.prodMk (continuous_arc _ _ _))
    rw [size, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx ↦ ?_
    have e1 : arc (mid z w (T + 1)) (half z w (T + 1)) 0 x = point (mid z w) (half z w) (T + 1) x := by
      rw [arc, point]; push_cast; ring
    have e2 : tr μ f (T + 1) (point (mid z w) (half z w) (T + 1) x) =
        Complex.exp (gauge (half z w) (imPart z') (rePart z') (T + 1) x) * wave μ f z z' w (T + 1) x := by
      rw [wave, seg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    have e3 : (gauge (half z w) (imPart z') (rePart z') (T + 1) x).re =
        half z w (T + 1) * imPart z' (T + 1) * x ^ 2 / 2 := by
      have : gauge (half z w) (imPart z') (rePart z') (T + 1) x =
          ((half z w (T + 1) * imPart z' (T + 1) * x ^ 2 / 2 : ℝ) : ℂ) -
            ((half z w (T + 1) * rePart z' (T + 1) * x : ℝ) : ℂ) * Complex.I := by
        rw [gauge]; push_cast; ring
      rw [this, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
    rw [e1, e2, norm_mul, mul_pow, Complex.norm_exp, e3]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) 2
    refine (le_abs_self _).trans ?_
    have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos c0, abs_of_nonneg (sq_nonneg x)]
    have := mul_le_mul r4 hx2 (sq_nonneg x) zero_le_one
    linarith
  have hM : 0 < ‖coef (wave μ f z z' w T) j‖ := norm_pos_iff.mpr h0
  have hM1 : 0 < ‖coef (wave μ f z z' w (T + 1)) j‖ := norm_pos_iff.mpr n0
  have gr : ‖coef (wave μ f z z' w (T + 1)) j‖ ≤ Real.exp Q * ‖coef (wave μ f z z' w T) j‖ := by
    rw [← Real.log_le_log_iff hM1 (by positivity), Real.log_mul (Real.exp_pos _).ne' hM.ne',
      Real.log_exp]
    linarith
  have fac : ‖Complex.exp (-(middle (posHalf P) (negHalf P) a T : ℂ) * (ζ - a T))‖ ≤ Real.exp X := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (abs_middle_le h.ends h.bal T) ?_ (norm_nonneg _) hK.le
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have : |ζ.re - a T| ≤ |ζ.re - mid z w T| + |mid z w T - a T| := abs_sub_le _ _ _
    linarith
  have sq : ‖tilted P a μ f T ζ / coef (wave μ f z z' w T) j‖ ^ 2 ≤ C₅ := by
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), tilted, norm_mul, mul_pow]
    have q1 : ‖tr μ f T ζ‖ ^ 2 ≤ Cs * (Real.exp 1 ^ 2 * (2 *
        (Real.exp Q * ‖coef (wave μ f z z' w T) j‖) ^ 2)) := by
      refine key.trans ?_
      refine mul_le_mul_of_nonneg_left (ene.trans ?_) hCs0.le
      refine mul_le_mul_of_nonneg_left (ns.trans ?_) (by positivity)
      have := pow_le_pow_left₀ hM1.le gr 2
      linarith
    calc _ ≤ Real.exp X ^ 2 * (Cs * (Real.exp 1 ^ 2 * (2 *
        (Real.exp Q * ‖coef (wave μ f z z' w T) j‖) ^ 2))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) fac 2) q1 (sq_nonneg _) (by positivity)
      _ = _ := by rw [hC₅]; ring
  have hn := norm_nonneg (tilted P a μ f T ζ / coef (wave μ f z z' w T) j)
  nlinarith

theorem norm_sin_le (x : ℂ) : ‖Complex.sin x‖ ≤ Real.exp ‖x‖ := by
  have h1 : ‖Complex.exp (-x * Complex.I)‖ ≤ Real.exp ‖x‖ := by
    refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  have h2 : ‖Complex.exp (x * Complex.I)‖ ≤ Real.exp ‖x‖ := by
    refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one]
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h3 := norm_sub_le (Complex.exp (-x * Complex.I)) (Complex.exp (x * Complex.I))
  linarith

/-- The sine is almost real near the real line. -/
theorem sin_im_le {x δ : ℝ} (hδ : |δ| ≤ 1) : |(Complex.sin (x + δ * Complex.I)).im| ≤ 2 * |δ| := by
  have e : Complex.sin (x + δ * Complex.I) = ((Real.sin x * Real.cosh δ : ℝ) : ℂ) +
      ((Real.cos x * Real.sinh δ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add,
    abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans ?_
  have h1 := Real.abs_exp_sub_one_le hδ
  have h2 := Real.abs_exp_sub_one_le (x := -δ) (by rwa [abs_neg])
  rw [abs_neg] at h2
  rw [abs_le] at h1 h2
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem point_sq {E U : ℂ} {φ B : ℝ} (hE : ‖E‖ ≤ B) (hB : B ≤ 1) (hφ : |φ| ≤ 1) :
    ‖Complex.exp E * U - φ‖ ^ 2 ≤ 18 * ‖U - φ‖ ^ 2 + 16 * B ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg E).trans hE
  set r := ‖U - φ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hU : ‖U‖ ≤ r + 1 := by
    have := norm_add_le (U - φ) (φ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (add_le_add_right hφ _)
  have e : Complex.exp E * U - φ = (Complex.exp E - 1) * U + (U - φ) := by ring
  have h1 : ‖Complex.exp E * U - φ‖ ≤ 2 * B * (r + 1) + r := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul]
    exact mul_le_mul ((Complex.norm_exp_sub_one_le (hE.trans hB)).trans (by linarith)) hU
      (norm_nonneg _) (by positivity)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (2 * B * (r + 1) + r) ^ 2 ≤ 2 * (2 * B * (r + 1)) ^ 2 + 2 * r ^ 2 := by
    nlinarith [sq_nonneg (2 * B * (r + 1) - r)]
  have h4 : (r + 1) ^ 2 ≤ 2 * r ^ 2 + 2 := by nlinarith [sq_nonneg (r - 1)]
  have h5 : 2 * (2 * B * (r + 1)) ^ 2 ≤ 8 * B ^ 2 * (2 * r ^ 2 + 2) := by
    calc _ = 8 * B ^ 2 * (r + 1) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : B ^ 2 * r ^ 2 ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hB0 hB) (sq_nonneg _)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The transform is almost real** at a height of the comparison, also next to the segment. -/
theorem Won.near_real (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) {y₀ C₃ η : ℝ}
    (hy₀ : 0 ≤ y₀) (hy₁ : y₀ ≤ top K) (hC₃ : 0 ≤ C₃) (hη : 0 < η) : ∀ᶠ T in atTop, ∀ s : ℝ,
      |s - mid z w T| ≤ C₃ * spread (posHalf P) (negHalf P) a T →
        |(tilted P a μ f T (s + y₀ * Complex.I) / coef (wave μ f z z' w T) j).im| ≤ η := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hC := h.fine.track.nonneg
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have hf0 := freq_nonneg j
  obtain ⟨C₄, hC₄, hnear⟩ := h.near_bound
  obtain ⟨D, hD, hprof⟩ := h.profile
  have hβ : 0 < nbhd K := by rw [nbhd]; positivity
  have hYβ : top K ≤ nbhd K / 3 := by
    rw [top, nbhd, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hβK : nbhd K ≤ 1 / (2 * K) := by
    rw [nbhd, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hK2 : 1 / (2 * K) ≤ 1 / K := one_div_le_one_div_of_le hK (by linarith)
  set β := nbhd K with hβd
  set r := β / 64 with hr
  have hr0 : 0 < r := by positivity
  set B := 4 * height l / K with hBd
  have hB0 : 0 < B := by positivity
  set N := K * (C + 1) + 2 / K ^ 2 + C / K with hN
  have hN0 : 0 < N := by positivity
  set C₅ := C₄ + Real.exp (2 * freq j) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set C₆ := 18 * (B / r * D ^ 2) + 32 * N ^ 2 with hC₆
  have hC₆0 : 0 < C₆ := by positivity
  have v0 := h.slow.lim
  have lim1 : Tendsto (fun T ↦ 8 * C₅ ^ 4 * (C₆ * spread (posHalf P) (negHalf P) a T ^ 2)) atTop (𝓝 0) := by
    simpa using ((v0.pow 2).const_mul C₆).const_mul (8 * C₅ ^ 4)
  have lim2 : Tendsto (fun T ↦ (N + C₃ / r + (freq j + 1) * C₃ / β) *
      spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by simpa using v0.const_mul _
  filter_upwards [hnear, hprof 1 one_pos, h.geo one_pos, h.exponent one_pos,
    lim1.eventually (gt_mem_nhds (show 0 < (η / 2) ^ 6 by positivity)),
    lim2.eventually (gt_mem_nhds (show 0 < min (1 / 4) (η / 4) by positivity))]
    with T g1 ⟨h0, cV, _, p1, _⟩ ⟨b1, b2, _, _, hv, hv1, _⟩ g2 g3 g4 s hs
  have g4a := g4.trans_le (min_le_left _ _)
  have g4b := g4.trans_le (min_le_right _ _)
  have hbβ : β ≤ half z w T := b1
  have b0 : 0 < half z w T := hβ.trans_le hbβ
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set M := coef (wave μ f z z' w T) j with hM
  set b := half z w T with hb
  set A := mid z w T with hA
  have e0 : (N + C₃ / r + (freq j + 1) * C₃ / β) * v =
      N * v + C₃ / r * v + (freq j + 1) * C₃ / β * v := by ring
  have n1 : 0 ≤ N * v := by positivity
  have n2 : 0 ≤ C₃ / r * v := by positivity
  have n3 : 0 ≤ (freq j + 1) * C₃ / β * v := by positivity
  rw [e0] at g4a g4b
  let q : ℂ → ℂ := fun ζ ↦ y₀ + r * ζ
  let Φ : ℂ → ℂ := fun ζ ↦ Complex.sin (freq j * (q ζ / b) + freq j)
  let F : ℂ → ℂ := fun ζ ↦ tilted P a μ f T (A + q ζ * Complex.I) / M - Φ ζ
  have dt : Differentiable ℂ (tilted P a μ f T) := by
    unfold tilted
    exact (Differentiable.cexp (by fun_prop)).mul (h.dens.differentiable T)
  have dq : Differentiable ℂ q := by simp only [q]; fun_prop
  have dF : Differentiable ℂ F := by
    refine ((dt.comp ((dq.mul_const Complex.I).const_add (A : ℂ))).div_const M).sub ?_
    exact Complex.differentiable_sin.comp (((dq.div_const (b : ℂ)).const_mul (freq j : ℂ)).add_const _)
  have q_re (ζ : ℂ) : (q ζ).re = y₀ + r * ζ.re := by
    simp only [q]; rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have q_im (ζ : ℂ) : (q ζ).im = r * ζ.im := by
    simp only [q]; rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  have q_norm (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) : ‖q ζ‖ ≤ β / 2 := by
    simp only [q]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy₀,
      Real.norm_of_nonneg hr0.le]
    have := mul_le_mul_of_nonneg_left hζ hr0.le
    linarith
  -- the function is bounded
  have bF (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) : ‖F ζ‖ ≤ C₅ := by
    refine (norm_sub_le _ _).trans (add_le_add (g1 _ ?_ ?_) ?_)
    · have e : (A + q ζ * Complex.I : ℂ).im = (q ζ).re := by simp
      rw [e]
      exact (Complex.abs_re_le_norm _).trans (q_norm ζ hζ)
    · have e : (A + q ζ * Complex.I : ℂ).re - A = -(q ζ).im := by simp
      rw [e, abs_neg, q_im, abs_mul, abs_of_pos hr0]
      have := (Complex.abs_im_le_norm ζ).trans hζ
      have := mul_le_mul_of_nonneg_left this hr0.le
      linarith
    · refine (norm_sin_le _).trans (Real.exp_le_exp.mpr ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hf0,
        Real.norm_of_nonneg b0.le]
      have : ‖q ζ‖ / b ≤ 1 := by
        rw [div_le_one b0]; linarith [q_norm ζ hζ]
      have := mul_le_mul_of_nonneg_left this hf0
      linarith
  -- the energy on the segment is small
  let u : ℝ → ℂ := fun x ↦ wave μ f z z' w T x / M
  have cu : Continuous u := cV.div_const M
  have cm := continuous_mode j
  let r₁ : ℝ → ℝ := fun x ↦ ‖u x - mode j x‖ ^ 2
  have cr : Continuous r₁ := by fun_prop
  have eF (x : ℝ) : F x = Complex.exp (shiftE P a z z' w T (y₀ + r * x)) * u ((y₀ + r * x) / b) -
      mode j ((y₀ + r * x) / b) := by
    have e1 : q x = ((y₀ + r * x : ℝ) : ℂ) := by simp only [q]; push_cast; rfl
    have e2 : Φ x = mode j ((y₀ + r * x) / b) := by
      simp only [Φ]
      rw [e1, mode, Two.angle, Complex.ofReal_sin]
      congr 1
      rw [freq]; push_cast; ring
    simp only [F]
    rw [e2, e1, tilted_eq b0.ne', mul_div_assoc]
  have pt (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ‖F x‖ ^ 2 ≤
      18 * r₁ ((r * x + y₀) / b) + 16 * (N * v) ^ 2 := by
    have hyK : |y₀ + r * x| ≤ 1 / K := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hy₀, abs_of_pos hr0]
      have := mul_le_of_le_one_right hr0.le (abs_le.mpr hx)
      linarith
    rw [eF, add_comm (r * x) y₀]
    exact point_sq (g2 _ hyK).1 (by linarith) (abs_mode_le j _)
  have hyr : -b ≤ r * (-1) + y₀ := by linarith
  have hyr' : r * 1 + y₀ ≤ b := by linarith
  have ene : ∫ x in (-1 : ℝ)..1, ‖F x‖ ^ 2 ≤ C₆ * v ^ 2 := by
    have cF : Continuous fun x : ℝ ↦ F x := dF.continuous.comp Complex.continuous_ofReal
    have cr' : Continuous fun x : ℝ ↦ r₁ ((r * x + y₀) / b) := cr.comp (by fun_prop)
    have m1 : ∫ x in (-1 : ℝ)..1, r₁ ((r * x + y₀) / b) ≤ B / r * D ^ 2 * v ^ 2 := by
      have e := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1)
        (fun y ↦ r₁ (y / b)) hr0.ne' y₀
      rw [e, smul_eq_mul]
      have q1 := int_scale cr (fun x ↦ sq_nonneg _) b0 hyr (by linarith) hyr'
      have q2 : b * ∫ x in (-1 : ℝ)..1, r₁ x ≤ B * (D * v) ^ 2 := mul_le_mul b2 p1
        (intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _) hB0.le
      calc _ ≤ r⁻¹ * (B * (D * v) ^ 2) := mul_le_mul_of_nonneg_left (q1.trans q2) (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; ring
    have i1 : IntervalIntegrable (fun x : ℝ ↦ 18 * r₁ ((r * x + y₀) / b)) volume (-1) 1 :=
      (cr'.const_mul 18).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun _ : ℝ ↦ 16 * (N * v) ^ 2) volume (-1) 1 :=
      continuous_const.intervalIntegrable _ _
    have m2 : ∫ x in (-1 : ℝ)..1, ‖F x‖ ^ 2 ≤
        ∫ x in (-1 : ℝ)..1, (18 * r₁ ((r * x + y₀) / b) + 16 * (N * v) ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num) ((cF.norm.pow 2).intervalIntegrable _ _)
        (i1.add i2) pt
    have m4 : ∫ x in (-1 : ℝ)..1, (18 * r₁ ((r * x + y₀) / b) + 16 * (N * v) ^ 2) =
        18 * (∫ x in (-1 : ℝ)..1, r₁ ((r * x + y₀) / b)) + 32 * (N * v) ^ 2 := by
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have m3 := mul_le_mul_of_nonneg_left m1 (by norm_num : (0 : ℝ) ≤ 18)
    have e1 : C₆ * v ^ 2 = 18 * (B / r * D ^ 2 * v ^ 2) + 32 * (N * v) ^ 2 := by
      rw [hC₆]; ring
    rw [e1]
    exact (m2.trans m4.le).trans (add_le_add_left m3 _)
  -- the point next to the segment
  let ζ : ℂ := (((-(s - A) / r : ℝ)) : ℂ) * Complex.I
  have hζ : ‖ζ‖ ≤ 1 / 4 := by
    simp only [ζ]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos hr0]
    refine (div_le_div_of_nonneg_right hs hr0.le).trans ?_
    have : C₃ * v / r = C₃ / r * v := by ring
    rw [this]; linarith
  have dsc := disc_of_energy dF hC₅0 bF hζ
  have sm : ‖F ζ‖ ≤ η / 2 := by
    have q1 : ‖F ζ‖ ^ 6 ≤ (η / 2) ^ 6 := by
      refine dsc.trans (le_trans ?_ g3.le)
      exact mul_le_mul_of_nonneg_left ene (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) q1
  have eq : q ζ = y₀ - ((s - A : ℝ) : ℂ) * Complex.I := by
    simp only [q, ζ]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
    ring
  have ept : (A : ℂ) + q ζ * Complex.I = s + y₀ * Complex.I := by
    rw [eq]; push_cast
    linear_combination -((s : ℂ) - A) * Complex.I_sq
  set δ := -(freq j * (s - A) / b) with hδ
  have eΦ : Φ ζ = Complex.sin (((freq j * (y₀ / b) + freq j : ℝ) : ℂ) + (δ : ℂ) * Complex.I) := by
    simp only [Φ]; rw [eq, hδ]; congr 1; push_cast; ring
  have hδ1 : |δ| ≤ (freq j + 1) * C₃ / β * v := by
    rw [hδ, abs_neg, abs_div, abs_mul, abs_of_nonneg hf0, abs_of_pos b0]
    calc _ ≤ (freq j + 1) * (C₃ * v) / β :=
          div_le_div₀ (by positivity) (mul_le_mul (by linarith) hs (abs_nonneg _) (by positivity)) hβ hbβ
      _ = _ := by ring
  have im1 := sin_im_le (x := freq j * (y₀ / b) + freq j) (δ := δ) (by linarith)
  have eT : tilted P a μ f T (s + y₀ * Complex.I) / M = F ζ + Φ ζ := by
    simp only [F]; rw [ept]; ring
  rw [eT, Complex.add_im, eΦ]
  refine (abs_add_le _ _).trans ?_
  have im2 := (Complex.abs_im_le_norm (F ζ)).trans sm
  linarith

/-- **A horizontal shift** of the size of the variances changes the mean by a small real part. -/
theorem Won.avg_shift (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) {C₃ : ℝ} (hC₃ : 0 ≤ C₃) :
    ∃ C₇, 0 < C₇ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, ∀ A : ℝ,
      |A - mid z w T| ≤ C₃ * spread (posHalf P) (negHalf P) a T →
        |((avg P a μ f K T A - avg P a μ f K T (mid z w T)) / coef (wave μ f z z' w T) j).re| ≤
          η * spread (posHalf P) (negHalf P) a T ∧
        |((avg P a μ f K T A - avg P a μ f K T (mid z w T)) / coef (wave μ f z z' w T) j).im| ≤
          C₇ * spread (posHalf P) (negHalf P) a T := by
  have hK := h.ends.pos
  have hπ := Real.pi_gt_three
  have hY : 0 < top K := by rw [top]; positivity
  have hβ : 0 < nbhd K := by rw [nbhd]; positivity
  have hYβ : top K ≤ nbhd K / 2 := by
    rw [top, nbhd, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨C₄, hC₄, hnear⟩ := h.near_bound
  refine ⟨2 * C₄ * C₃ + 1, by positivity, fun η hη ↦ ?_⟩
  set η₁ := η / (2 * (C₃ + 1)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have lim : Tendsto (fun T ↦ C₃ * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.slow.lim.const_mul C₃
  filter_upwards [hnear, h.near_real le_rfl hY.le hC₃ hη₁0, h.near_real hY.le le_rfl hC₃ hη₁0,
    h.slow.pos, lim.eventually (gt_mem_nhds (show 0 < nbhd K / 32 by positivity))]
    with T g1 g2 g3 hv g4 A hA
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set M := coef (wave μ f z z' w T) j with hM
  set A₀ := mid z w T with hA₀
  have dt : Differentiable ℂ (tilted P a μ f T) := by
    unfold tilted
    exact (Differentiable.cexp (by fun_prop)).mul (h.dens.differentiable T)
  -- Cauchy's theorem on the rectangle between the two segments
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (tilted P a μ f T) (A₀ : ℂ)
    (A + top K * Complex.I) dt.differentiableOn
  have r1 : (A₀ : ℂ).re = A₀ := Complex.ofReal_re _
  have r2 : (A₀ : ℂ).im = 0 := Complex.ofReal_im _
  have r3 : (A + top K * Complex.I : ℂ).re = A := by simp
  have r4 : (A + top K * Complex.I : ℂ).im = top K := by simp
  rw [r1, r2, r3, r4] at rect
  let H : ℝ → ℂ := fun s ↦ (tilted P a μ f T (s + top K * Complex.I) -
    tilted P a μ f T (s + (0 : ℝ) * Complex.I)) / M
  have cH : Continuous H := by
    have c1 : Continuous fun s : ℝ ↦ tilted P a μ f T (s + top K * Complex.I) :=
      dt.continuous.comp (by fun_prop)
    have c2 : Continuous fun s : ℝ ↦ tilted P a μ f T (s + (0 : ℝ) * Complex.I) :=
      dt.continuous.comp (by fun_prop)
    exact (c1.sub c2).div_const M
  have eH : (avg P a μ f K T A - avg P a μ f K T A₀) / M = -Complex.I * ∫ s in A₀..A, H s := by
    have c1 : Continuous fun s : ℝ ↦ tilted P a μ f T (s + top K * Complex.I) :=
      dt.continuous.comp (by fun_prop)
    have c2 : Continuous fun s : ℝ ↦ tilted P a μ f T (s + (0 : ℝ) * Complex.I) :=
      dt.continuous.comp (by fun_prop)
    have e1 : ∫ s in A₀..A, H s = M⁻¹ * ((∫ s in A₀..A, tilted P a μ f T (s + top K * Complex.I)) -
        ∫ s in A₀..A, tilted P a μ f T (s + (0 : ℝ) * Complex.I)) := by
      rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        ← cint_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [H]; rw [div_eq_inv_mul]
    rw [e1, avg, avg, div_eq_inv_mul]
    simp only [smul_eq_mul] at rect
    have alg {X₀ X₁ J₁ J₀ : ℂ} (h : X₀ - X₁ + Complex.I * J₁ - Complex.I * J₀ = 0) :
        M⁻¹ * (J₁ - J₀) = -Complex.I * (M⁻¹ * (X₁ - X₀)) := by
      linear_combination -(Complex.I * M⁻¹) * h + M⁻¹ * (J₁ - J₀) * Complex.I_sq
    exact alg rect
  have near (s : ℝ) (hs : s ∈ uIoc A₀ A) : |s - A₀| ≤ C₃ * v := by
    refine le_trans ?_ hA
    rcases le_total A₀ A with hle | hle
    · rw [uIoc_of_le hle] at hs
      rw [abs_of_pos (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
    · rw [uIoc_of_ge hle] at hs
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
  have hIm : |∫ s in A₀..A, (H s).im| ≤ η * v := by
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := A₀) (b := A) (C := 2 * η₁)
      (f := fun s ↦ (H s).im) fun s hs ↦ by
        have q1 := g2 s (near s hs)
        have q2 := g3 s (near s hs)
        simp only [H]
        rw [sub_div, Complex.sub_im, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs] at q
    refine q.trans ?_
    calc _ ≤ 2 * η₁ * (C₃ * v) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = C₃ / (C₃ + 1) * (η * v) := by rw [hη₁]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have hRe : |∫ s in A₀..A, (H s).re| ≤ (2 * C₄ * C₃ + 1) * v := by
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := A₀) (b := A) (C := 2 * C₄)
      (f := fun s ↦ (H s).re) fun s hs ↦ by
        have q0 := (near s hs).trans g4.le
        have q1 := g1 (s + top K * Complex.I) (by
          have : (s + top K * Complex.I : ℂ).im = top K := by simp
          rw [this, abs_of_pos hY]; exact hYβ) (by
          have : (s + top K * Complex.I : ℂ).re = s := by simp
          rw [this]; exact q0)
        have q2 := g1 (s + (0 : ℝ) * Complex.I) (by
          have : (s + (0 : ℝ) * Complex.I : ℂ).im = 0 := by simp
          rw [this, abs_zero]; positivity) (by
          have : (s + (0 : ℝ) * Complex.I : ℂ).re = s := by simp
          rw [this]; exact q0)
        refine (Complex.abs_re_le_norm _).trans ?_
        simp only [H]
        rw [sub_div]
        exact (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs] at q
    refine q.trans ?_
    have := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * C₄)
    linarith
  rw [eH]
  constructor
  · have e : (-Complex.I * ∫ s in A₀..A, H s).re = ∫ s in A₀..A, (H s).im := by
      rw [← cint_im cH]; simp
    rw [e]; exact hIm
  · have e : (-Complex.I * ∫ s in A₀..A, H s).im = -∫ s in A₀..A, (H s).re := by
      rw [← cint_re cH]; simp
    rw [e, abs_neg]; exact hRe

end MMSE.Two
