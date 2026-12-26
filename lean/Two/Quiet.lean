import Two.Alone

/-! Exponential closeness: the transform of the difference is exponentially small compared with the
transform of the laws, first on one segment and then on every disc. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K C T₂ : ℝ}
  {a a' b b' u g : ℝ → ℝ} {l : ℕ} {z z' z'' w w' : ℝ → ℂ} {C₀ T₀ : ℝ}

/-- The mass of a half law is the exponential of a primitive of the rate of the mode of the law. -/
theorem Track.mass (t : Track P a l z z' z'' w w' g C₀ T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (hg : ∀ T, T₀ < T → spread (posHalf P) (negHalf P) a T ≤ g T) :
    ∃ (Ω : ℝ → ℝ) (M T₁ : ℝ), T₀ < T₁ ∧ ∀ T, T₁ ≤ T →
      HasDerivAt Ω (heatK z w T * freq (2 * l + 1) ^ 2 + rate₀ z z' w T) T ∧
      |Real.log (mom (posHalf P) a 0 T) - Ω T| ≤ M := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  have hh := height_pos l
  obtain ⟨S₁, hS₁, hgeo⟩ := t.geometry hP hB
  obtain ⟨D₁, S₂, hD₁, hS₂, -, hrate⟩ := t.coefs hP hB
  obtain ⟨D₃, S₅, hD₃, hS₅, hmass⟩ := mass_rate hP hB
  set S := max S₁ (max S₂ S₅) with hS
  have j1 : S₁ ≤ S := le_max_left _ _
  have j2 : S₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have j5 : S₅ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hTS : T₀ < S := hS₁.trans_le j1
  have pos (T : ℝ) (hT : S ≤ T) : 0 < half z w T := by
    obtain ⟨-, -, b1, -⟩ := hgeo T (j1.trans hT)
    exact lt_of_lt_of_le (by positivity) b1
  obtain ⟨c1, c2, -⟩ := t.cont hTS pos
  obtain ⟨Ω, hΩ⟩ := exists_primitive ((c1.mul (continuousOn_const (c := freq (2 * l + 1) ^ 2))).add c2)
  obtain ⟨D₄, hD₄, hr⟩ := hrate (2 * l + 1)
  simp only [freq_height, div_self hh.ne', one_pow, one_mul] at hr
  choose! mpos lr hlr hlr' using hmass
  obtain ⟨M₁, hM₁⟩ := Summed.bound (g := g) (T₀ := S) (C := D₃ + D₄)
    (f := fun T ↦ Real.log (mom (posHalf P) a 0 T) - Ω T)
    (f' := fun T ↦ lr T - (heatK z w T * freq (2 * l + 1) ^ 2 + rate₀ z z' w T))
    (t.sum.mono hTS.le) fun T hT ↦ by
      refine ⟨(hlr T (j5.trans hT.le)).sub (hΩ T hT), ?_⟩
      have h1 := hlr' T (j5.trans hT.le)
      have h2 := hr T (j2.trans hT.le)
      have h3 := mul_le_mul_of_nonneg_left (hg T (hTS.trans hT)) hD₃
      rw [freq_height]
      set q := (halfGap (posHalf P) (negHalf P) a T ^ 2 - middle (posHalf P) (negHalf P) a T ^ 2) / 2
      have e : lr T - (heatK z w T * height l ^ 2 + rate₀ z z' w T) =
          (lr T - q) - (heatK z w T * height l ^ 2 + rate₀ z z' w T - q) := by ring
      beta_reduce
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
  exact ⟨Ω, M₁, S + 1, by linarith, fun T hT ↦ ⟨hΩ T (by linarith), hM₁ T hT⟩⟩

/-- **The energy of the difference is exponentially small.** -/
theorem Pair.quiet (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R)
    (t : Track P a l z z' z'' w w' (both₂ P R a b u) C₀ T₀)
    (h0 : ∀ T, T₀ < T → tr volume (tails P R) T (z T + w T) = 0) :
    ∃ c D T₁, 0 < c ∧ 0 ≤ D ∧ T₀ < T₁ ∧ ∀ T, T₁ ≤ T →
      Two.size (wave volume (tails P R) z z' w) T ≤
        D * Real.exp (-(c * T)) * mom (posHalf P) a 0 T ^ 2 := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have hK := h.endP.pos
  have hh := height_pos l
  obtain ⟨S₀, hS₀, -, -, -, -, hboth⟩ := h.both
  -- enlarge the starting time of the comparison of the two rates
  have t' : Track P a l z z' z'' w w' (both₂ P R a b u) C₀ (max T₀ S₀) := by
    have sub : Ioi (max T₀ S₀) ⊆ Ioi T₀ := Ioi_subset_Ioi (le_max_left _ _)
    have up {T : ℝ} (hT : max T₀ S₀ < T) : T₀ < T := (le_max_left _ _).trans_lt hT
    exact ⟨t.nonneg, t.one.trans (le_max_left _ _), fun T hT ↦ t.dz T (up hT),
      fun T hT ↦ t.dz' T (up hT), fun T hT ↦ t.dw T (up hT), t.cz'.mono sub, t.cz''.mono sub,
      t.cw'.mono sub, fun T hT ↦ t.near T (up hT), fun T hT ↦ t.speed T (up hT),
      fun T hT ↦ t.accel T (up hT), fun T hT ↦ t.im T (up hT), fun T hT ↦ t.vel T (up hT),
      fun T hT ↦ t.bound T (up hT), t.sum.mono (le_max_left _ _), t.lim, t.small⟩
  obtain ⟨Φ, M, S₁, hS₁, hΦ⟩ := t'.mass h.endP h.balP fun T hT ↦
    (hboth T ((le_max_right _ _).trans_lt hT)).2
  obtain ⟨D₁, S₂, hD₁, hS₂, hco, -⟩ := t.coefs h.endP h.balP
  obtain ⟨j, Ω, c, C₁, S₃, hj, hjl, hc, hS₃, hwin, hΩ⟩ := h.rival hne t h0
  obtain ⟨S₄, hS₄⟩ := eventually_atTop.mp (hwin.eventually (lt_mem_nhds
    (show (1 / 2 : ℝ) < 1 by norm_num)))
  set V := wave volume (tails P R) z z' w with hV
  set κ₀ := K ^ 2 / (32 * height l ^ 2) with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  set γ := freq (2 * l + 1) ^ 2 - freq j ^ 2 with hγ
  have hγ0 : 0 < γ := by
    have h1 : freq j < freq (2 * l + 1) := by
      unfold freq
      have : (j : ℝ) < ((2 * l + 1 : ℕ) : ℝ) := by exact_mod_cast hjl
      have := Real.pi_pos
      gcongr
    have := pow_lt_pow_left₀ h1 (freq_nonneg j) two_ne_zero
    linarith
  set S := max (max S₁ S₂) (max S₃ S₄) with hS
  have j1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have j2 : S₂ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have j3 : S₃ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have j4 : S₄ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have mono : MonotoneOn (fun T ↦ Φ T - Ω T - κ₀ * γ * T) (Ici S) := by
    have hd (T : ℝ) (hT : S ≤ T) : HasDerivAt (fun T ↦ Φ T - Ω T - κ₀ * γ * T)
        ((heatK z w T * freq (2 * l + 1) ^ 2 + rate₀ z z' w T) -
          (heatK z w T * freq j ^ 2 + rate₀ z z' w T) - κ₀ * γ) T := by
      have h1 : HasDerivAt (fun T ↦ κ₀ * γ * T) (κ₀ * γ) T := by
        simpa using (hasDerivAt_id T).const_mul (κ₀ * γ)
      exact ((hΦ T (j1.trans hT)).1.sub (hΩ T (j3.trans hT)).1).sub h1
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S)
      (fun T hT ↦ (hd T hT).continuousAt.continuousWithinAt)
      (fun T hT ↦ (hd T (interior_subset hT)).hasDerivWithinAt) fun T hT ↦ ?_
    have hT' : S ≤ T := interior_subset hT
    have h1 := (hco T (j2.trans hT')).1
    have h2 := mul_le_mul_of_nonneg_right h1 hγ0.le
    have e : (heatK z w T * freq (2 * l + 1) ^ 2 + rate₀ z z' w T) -
        (heatK z w T * freq j ^ 2 + rate₀ z z' w T) = heatK z w T * γ := by rw [hγ]; ring
    rw [e]
    linarith
  set q := Φ S - Ω S - κ₀ * γ * S with hq
  refine ⟨2 * (κ₀ * γ), 2 * (C₁ * Real.exp (M - q)) ^ 2, S, by positivity, by positivity,
    hS₃.trans_le j3, fun T hT ↦ ?_⟩
  obtain ⟨-, w1, -, w3⟩ := hΩ T (j3.trans hT)
  have w4 := hS₄ T (j4.trans hT)
  rw [lt_div_iff₀ w1] at w4
  have hm := mom_zero_pos h.balP.abs_right a T
  have h1 : q ≤ Φ T - Ω T - κ₀ * γ * T := mono self_mem_Ici hT hT
  have h2 := (abs_le.mp (hΦ T (j1.trans hT)).2).1
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans w3) (Real.exp_pos _)
  have h3 : Real.exp (Ω T) ≤ Real.exp (M - q) * Real.exp (-(κ₀ * γ * T)) * mom (posHalf P) a 0 T := by
    nth_rw 1 [← Real.exp_log hm]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (w3.trans (mul_le_mul_of_nonneg_left h3 hC₁)) 2
  have h5 : Real.exp (-(2 * (κ₀ * γ) * T)) = Real.exp (-(κ₀ * γ * T)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h5]
  calc _ ≤ 2 * ‖coef (V T) j‖ ^ 2 := by linarith
    _ ≤ 2 * (C₁ * (Real.exp (M - q) * Real.exp (-(κ₀ * γ * T)) * mom (posHalf P) a 0 T)) ^ 2 := by
        linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The transform of the difference is exponentially small on discs.** -/
theorem Pair.hush (h : Pair P R K a a' b b' C T₂ u) (hne : P ≠ R)
    (t : Track P a l z z' z'' w w' (both₂ P R a b u) C₀ T₀)
    (h0 : ∀ T, T₀ < T → tr volume (tails P R) T (z T + w T) = 0) {U : ℝ} (hU : 0 ≤ U) :
    ∃ c D T₁, 0 < c ∧ 0 ≤ D ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → ∀ ζ : ℂ, ‖ζ - a T‖ ≤ U →
      ‖tr volume (tails P R) T ζ‖ ≤ D * Real.exp (-(c * T)) * mom (posHalf P) a 0 T := by
  have := h.endP.halves.neZero_right
  have := h.endP.halves.neZero_left
  have hK := h.endP.pos
  have hh := height_pos l
  obtain ⟨S₁, hS₁, hgeo⟩ := t.geometry h.endP h.balP
  obtain ⟨U₁, M, S₂, hU₁, hM, hS₂, hdisc⟩ := t.disc h.endP h.balP
  obtain ⟨c, X, S₃, hc, hX, hS₃, hq⟩ := h.quiet hne t h0
  set β := height l / (4 * K) with hβ
  have hβ0 : 0 < β := by positivity
  set B := 4 * height l / K with hB
  have hB0 : 0 < B := by positivity
  set r := (U + U₁) / β + 1 with hr
  have hr1 : 1 ≤ r := by
    have : 0 ≤ (U + U₁) / β := by positivity
    linarith
  set U₂ := U₁ + B * (4 * r ^ 2) with hU₂
  obtain ⟨C₁, S₄, hC₁, hS₄, hsm⟩ := h.small (U := U₂) (by positivity)
  set f := tails P R with hf
  have fint : Integrable f := (tails_dens hK.le h.endP.bound h.endR.bound).int
  have fout := tails_out h.endP.bound h.endR.bound
  set D := 1 + C₁ + 8 * (C₁ + 1) ^ 4 * (Real.exp M ^ 2 * X) with hD
  have hY0 : 0 ≤ 8 * (C₁ + 1) ^ 4 * (Real.exp M ^ 2 * X) := by positivity
  have hD1 : 1 ≤ D := by linarith
  set S := max (max S₁ S₂) (max S₃ S₄) with hS
  have j1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have j2 : S₂ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have j3 : S₃ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have j4 : S₄ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c / 12, D, S, by positivity, by positivity, hS₄.trans j4, fun T hT ζ hζ ↦ ?_⟩
  have hT1 : 1 ≤ T := hS₄.trans (j4.trans hT)
  have hT0 : 0 < T := by linarith
  have hTT : T₀ < T := hS₁.trans_le (j1.trans hT)
  obtain ⟨-, -, b1, b2, -⟩ := hgeo T (j1.trans hT)
  obtain ⟨g1, g2⟩ := hdisc T (j2.trans hT)
  have hb0 : 0 < half z w T := hβ0.trans_le b1
  have hbC : (half z w T : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  set s := mom (posHalf P) a 0 T with hs
  have hs0 : 0 < s := mom_zero_pos h.balP.abs_right a T
  have hmid : ‖(mid z w T : ℂ) - a T‖ ≤ U₁ := by
    have := (g2 0 (by simp)).1
    simpa [point] using this
  let F : ℂ → ℂ := fun x ↦ trans f T (mid z w T + half z w T * x * Complex.I)
  have hF : Differentiable ℂ F := (trans_differentiable fint fout hK.le T).comp (by fun_prop)
  have big (x : ℂ) (hx : ‖x‖ ≤ 4 * r ^ 2) : ‖F x‖ ≤ C₁ * s := by
    have h1 : ‖(mid z w T : ℂ) + half z w T * x * Complex.I - a T‖ ≤ U₂ := by
      have e : (mid z w T : ℂ) + half z w T * x * Complex.I - a T =
        ((mid z w T : ℂ) - a T) + half z w T * x * Complex.I := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add hmid ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hb0]
      exact mul_le_mul b2 hx (norm_nonneg _) hB0.le
    refine (hsm T (j4.trans hT) _ _ h1 (g1.trans ?_) (h0 T hTT)).trans ?_
    · have : 0 ≤ B * (4 * r ^ 2) := by positivity
      linarith
    · rw [div_le_iff₀ hT0]
      exact le_mul_of_one_le_right (by positivity) hT1
  have hC₁D : C₁ ≤ D := by linarith
  set m := D * s * Real.exp (-(c / 6 * T)) with hm
  have hm0 : 0 < m := by positivity
  have he1 : Real.exp (-(c / 6 * T)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ c / 6 * T := by positivity
    linarith
  have hmM : m ≤ D * s := mul_le_of_le_one_right (by positivity) he1
  -- the energy
  have energy : ∫ x in (-1 : ℝ)..1, ‖F x‖ ^ 2 ≤ Real.exp M ^ 2 * (X * Real.exp (-(c * T)) * s ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq T (j3.trans hT)) (by positivity))
    change _ ≤ _ * ∫ x in (-1 : ℝ)..1, _
    have hFc : Continuous fun x : ℝ ↦ F x := hF.continuous.comp Complex.continuous_ofReal
    have hVn (x : ℝ) : ‖wave volume f z z' w T x‖ = ‖F x‖ *
        Real.exp (-(half z w T * imPart z' T * x ^ 2 / 2)) := by
      rw [wave, seg, norm_mul, norm_gauge, mul_comm]; rfl
    have hVc : Continuous fun x ↦ ‖wave volume f z z' w T x‖ ^ 2 := by
      have : (fun x ↦ ‖wave volume f z z' w T x‖ ^ 2) = fun x : ℝ ↦ (‖F x‖ *
        Real.exp (-(half z w T * imPart z' T * x ^ 2 / 2))) ^ 2 := funext fun x ↦ by rw [hVn]
      rw [this]
      have := hFc.norm
      fun_prop
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) ((hFc.norm.pow 2).intervalIntegrable _ _)
      ((hVc.const_mul _).intervalIntegrable _ _) fun x hx ↦ ?_
    rw [← mul_pow, hVn]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)
    linarith [(abs_le.mp (g2 x hx).2).2]
  -- a small disc
  have small (x : ℂ) (hx : ‖x‖ ≤ 1 / 4) : ‖F x‖ ≤ m := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hm0.le ?_
    have h1 := disc_of_energy hF (M := (C₁ + 1) * s) (by positivity) (fun x hx ↦ (big x (by
      nlinarith)).trans (by nlinarith)) hx
    have e : Real.exp (-(c / 6 * T)) ^ 6 = Real.exp (-(c * T)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc _ ≤ 8 * ((C₁ + 1) * s) ^ 4 * (Real.exp M ^ 2 * (X * Real.exp (-(c * T)) * s ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left energy (by positivity))
      _ = 8 * (C₁ + 1) ^ 4 * (Real.exp M ^ 2 * X) * (s ^ 6 * Real.exp (-(c * T))) := by ring
      _ ≤ D ^ 6 * (s ^ 6 * Real.exp (-(c * T))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc _ ≤ D := by linarith
            _ ≤ D ^ 6 := le_self_pow₀ hD1 (by norm_num)
      _ = m ^ 6 := by rw [hm, mul_pow, mul_pow, e]; ring
  -- the large disc
  set x := (ζ - mid z w T) / (half z w T * Complex.I) with hx
  have hback : (mid z w T : ℂ) + half z w T * x * Complex.I = ζ := by
    rw [hx]; field_simp [Complex.I_ne_zero]; ring
  have hxr : ‖x‖ ≤ r := by
    rw [hx, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb0, div_le_iff₀ hb0]
    have e : ζ - mid z w T = (ζ - a T) - ((mid z w T : ℂ) - a T) := by ring
    have h1 : ‖ζ - mid z w T‖ ≤ U + U₁ := by
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add hζ hmid)
    have h2 : (U + U₁) / β * β = U + U₁ := div_mul_cancel₀ _ hβ0.ne'
    have h3 : r * β ≤ r * half z w T := mul_le_mul_of_nonneg_left b1 (by linarith)
    have h4 : r * β = U + U₁ + β := by rw [hr, add_mul, h2, one_mul]
    linarith
  have h1 := small_grow hF (r := r) (by linarith) (M := D * s) (fun x hx ↦ (big x hx).trans
    (mul_le_mul_of_nonneg_right hC₁D hs0.le)) hm0 hmM small hxr
  change ‖trans f T (mid z w T + half z w T * x * Complex.I)‖ ≤ _ at h1
  rw [hback] at h1
  refine h1.trans (le_of_eq ?_)
  have e : m * (D * s) = (D * Real.exp (-(c / 12 * T)) * s) ^ 2 := by
    have : Real.exp (-(c / 6 * T)) = Real.exp (-(c / 12 * T)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hm, this]; ring
  rw [e, Real.sqrt_sq (by positivity)]

end MMSE.Two
