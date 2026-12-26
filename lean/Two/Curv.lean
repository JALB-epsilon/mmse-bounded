import Two.Model

/-! The normalized second derivative of a law near a late time: holomorphic in time and space, and
close to the model. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P : Measure ℝ} [IsProbabilityMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {z : ℝ → ℂ} {j : ℤ}
  {C₀ T₀ : ℝ}

/-- The size of the error. -/
def tiny (P : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := spread (posHalf P) (negHalf P) a T + 1 / T

set_option maxHeartbeats 1000000 in
/-- **The second derivative near a late time.** -/
theorem local_curv (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) : ∃ C T₁, 0 ≤ C ∧ 2 ≤ T₁ ∧ T₀ ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      |Balance.slope (posHalf P) (negHalf P) a T| ≤ 1 ∧ K / 2 ≤ halfGap (posHalf P) (negHalf P) a T ∧
      halfGap (posHalf P) (negHalf P) a T ≤ 2 * K ∧ ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball 0 1) ∧
        DifferentiableOn ℂ (Function.uncurry (shape P a j T ω)) (ball 0 1 ×ˢ ball 0 (radius K)) ∧
        (∀ t ∈ ball (0 : ℂ) 1, ‖ω t‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
          Unit (shape P a j T ω t) (radius K) ∧ ∀ s ∈ ball (0 : ℂ) (radius K),
            ‖shape P a j T ω t s - model (Balance.slope (posHalf P) (negHalf P) a T)
              (halfGap (posHalf P) (negHalf P) a T) s‖ ≤ C * tiny P a T) ∧
        ∀ t : ℝ, |t| < 1 → line P a j T t + ω t = z (T + t) ∧ weight P (T + t) (z (T + t)) ≠ 0 ∧
          curv P (T + t) (z (T + t)) = shape P a j T ω t := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := h.pos
  set p := posHalf P with hp
  set n := negHalf P with hn
  set q := |height j| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  set U := 2 * q / K + 3 with hU
  obtain ⟨C₁, S₁, hC₁, -, l1⟩ := local_zero hP h hz
  obtain ⟨C₂, S₂, hC₂, -, f1⟩ := h.frame_near U 1
  obtain ⟨C₃, S₃, hC₃, -, f2⟩ := h.deriv_frame_near U 1
  set G := 2 * (2 + 2 * q / K) + 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set E := (2 * C₂ / K + 6 * C₁) + (2 * C₃ / K + 12 * K * C₁) + G + (1 + 2 * K) * C₁ with hE
  have hE0 : 0 ≤ E := by positivity
  have hsm : Tendsto (fun T ↦ E * tiny P a T) atTop (𝓝 0) := by
    have := (h.tendsto_spread.add (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)).const_mul E
    simpa [tiny] using this
  obtain ⟨S₄, hS₄⟩ := eventually_atTop.mp (hsm.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 2048 by norm_num)))
  obtain ⟨S₅, hS₅⟩ := eventually_atTop.mp
    (h.tendsto_slope.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp)))
  refine ⟨C₁ + 64 * E, max (max (max S₁ S₂) (max S₃ S₄)) (max (max S₅ 2) (T₀ + 1)), by positivity,
    (le_max_right S₅ 2).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, fun T hT ↦ ?_⟩
  · exact (by linarith : T₀ ≤ T₀ + 1).trans ((le_max_right _ _).trans (le_max_right _ _))
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨i1, i2⟩, i3, i4⟩, ⟨i5, i6⟩, i7⟩ := hT
  obtain ⟨ω, hω, w1, w2⟩ := l1 T i1
  obtain ⟨k1, k2, g1⟩ := f1 T i2
  obtain ⟨-, -, g2⟩ := f2 T i3
  have g4 := (hS₄ T i4).le
  have g5 := (hS₅ T i5).le
  have hT0 : 0 < T := by linarith
  set v := spread p n a T with hv
  have hv0 : 0 ≤ v := h.spread_nonneg T
  set k := halfGap p n a T with hk
  set d := middle p n a T with hd
  set δ := Balance.slope p n a T with hδ
  have hδd : δ = d + a T / T := rfl
  have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hknorm : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have hT1 : 0 < 1 / T := by positivity
  have hx : tiny P a T = v + 1 / T := rfl
  have hvx : v ≤ tiny P a T := by rw [hx]; linarith
  have hTx : 1 / T ≤ tiny P a T := by rw [hx]; linarith
  have hx0 : 0 ≤ tiny P a T := hv0.trans hvx
  set x := tiny P a T
  set u₀ : ℂ := (height j / k : ℝ) * Complex.I with hu₀
  have hku (w : ℂ) : (k : ℂ) * (u₀ + w) = (height j : ℝ) * Complex.I + k * w := by
    rw [hu₀]; push_cast; field_simp
  have hu₀n : ‖u₀‖ ≤ 2 * q / K := by
    rw [hu₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hk0, div_le_div_iff₀ hk0 hK]
    nlinarith
  set κ : ℂ := (sgn j * k)⁻¹ with hκ
  have hsj := sgn_ne j
  have hκ0 : κ ≠ 0 := inv_ne_zero (mul_ne_zero hsj hkC)
  have hκn : ‖κ‖ ≤ 2 / K := by
    rw [hκ, norm_inv, norm_mul, norm_sgn, one_mul, hknorm, inv_eq_one_div, div_le_div_iff₀ hk0 hK]
    linarith
  -- the partial constants
  have p1 : (2 * C₂ / K + 6 * C₁) * v ≤ E * x := mul_le_mul (by
    have : 0 ≤ (2 * C₃ / K + 12 * K * C₁) + G + (1 + 2 * K) * C₁ := by positivity
    linarith) hvx hv0 hE0
  have p2 : (2 * C₃ / K + 12 * K * C₁) * v ≤ E * x := mul_le_mul (by
    have : 0 ≤ (2 * C₂ / K + 6 * C₁) + G + (1 + 2 * K) * C₁ := by positivity
    linarith) hvx hv0 hE0
  have p3 : G * (1 / T) ≤ E * x := mul_le_mul (by
    have : 0 ≤ (2 * C₂ / K + 6 * C₁) + (2 * C₃ / K + 12 * K * C₁) + (1 + 2 * K) * C₁ := by positivity
    linarith) hTx hT1.le hE0
  have p4 : (1 + 2 * K) * C₁ * v ≤ E * x := mul_le_mul (by
    have : 0 ≤ (2 * C₂ / K + 6 * C₁) + (2 * C₃ / K + 12 * K * C₁) + G := by positivity
    linarith) hvx hv0 hE0
  have hC₁v : 0 ≤ C₁ * v := by positivity
  have s1 : C₁ * v ≤ 1 / 2048 := by nlinarith
  have s2 : 2 * K * (C₁ * v) ≤ 1 / 2048 := by nlinarith
  have exp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  -- the two estimates for the frame
  have near (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (s : ℂ) (hs : s ∈ ball (0 : ℂ) (radius K)) :
      ‖frame p n a T t (u₀ + ω t + s) * κ - 2 * (Complex.sinh (k * s) / k)‖ ≤ E * x ∧
      ‖deriv (frame p n a T t) (u₀ + ω t + s) * κ - 2 * Complex.cosh (k * s)‖ ≤ E * x := by
    have ht' := (mem_ball_zero_iff.mp ht).le
    obtain ⟨b1, b2, -, -⟩ := disc_sizes hK g5 hk0 k2 hs
    have hωn := (w1 t ht).1
    have hωs : ‖ω t + s‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
    have hU' : ‖u₀ + (ω t + s)‖ ≤ U := (norm_add_le _ _).trans (by linarith)
    have hkω : ‖(k : ℂ) * ω t‖ ≤ 2 * K * (C₁ * v) := by
      rw [norm_mul, hknorm]; exact mul_le_mul k2 hωn (norm_nonneg _) (by positivity)
    have hk1 : ‖(k : ℂ) * (ω t + s)‖ ≤ 1 := by
      rw [mul_add]; exact (norm_add_le _ _).trans (by linarith)
    have hk3 : ‖(k : ℂ) * s‖ ≤ 1 := b2.trans (by norm_num)
    have ed : (k : ℂ) * (ω t + s) - k * s = k * ω t := by ring
    have h1 := g1 t (u₀ + (ω t + s)) ht' hU'
    have h2 := g2 t (u₀ + (ω t + s)) ht' hU'
    rw [hku, cosh_shift] at h1
    rw [hku, sinh_shift] at h2
    have h3 := norm_sinh_sub_sinh_le hk1 hk3
    have h4 := norm_cosh_sub_cosh_le hk1 hk3
    rw [ed] at h3 h4
    rw [add_assoc]
    constructor
    · have e1 : frame p n a T t (u₀ + (ω t + s)) * κ - 2 * (Complex.sinh (k * s) / k) =
          (frame p n a T t (u₀ + (ω t + s)) - 2 * (sgn j * Complex.sinh (k * (ω t + s)))) * κ +
            2 * ((Complex.sinh (k * (ω t + s)) - Complex.sinh (k * s)) / k) := by
        rw [hκ]; field_simp; ring
      have h5 : ‖(Complex.sinh (k * (ω t + s)) - Complex.sinh (k * s)) / k‖ ≤ 3 * (C₁ * v) := by
        rw [norm_div, hknorm, div_le_iff₀ hk0]
        refine h3.trans ?_
        rw [norm_mul, hknorm]
        calc Real.exp 1 * (k * ‖ω t‖) ≤ 3 * (k * (C₁ * v)) := by gcongr
          _ = _ := by ring
      have h6 := mul_le_mul h1 hκn (norm_nonneg _) (by positivity)
      have h7 : C₂ * v * (2 / K) = 2 * C₂ / K * v := by ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      linarith
    · have e1 : deriv (frame p n a T t) (u₀ + (ω t + s)) * κ - 2 * Complex.cosh (k * s) =
          (deriv (frame p n a T t) (u₀ + (ω t + s)) -
            2 * k * (sgn j * Complex.cosh (k * (ω t + s)))) * κ +
            2 * (Complex.cosh (k * (ω t + s)) - Complex.cosh (k * s)) := by
        rw [hκ]; field_simp; ring
      have h5 : ‖Complex.cosh (k * (ω t + s)) - Complex.cosh (k * s)‖ ≤ 3 * (2 * K * (C₁ * v)) :=
        h4.trans (mul_le_mul exp1 hkω (norm_nonneg _) (by norm_num))
      have h6 := mul_le_mul h2 hκn (norm_nonneg _) (by positivity)
      have h7 : C₃ * v * (2 / K) = 2 * C₃ / K * v := by ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      linarith
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) (radius K) := mem_ball_self (radius_pos hK)
  have base (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :
      ‖deriv (frame p n a T t) (u₀ + ω t) * κ - 2‖ ≤ E * x := by
    have := (near t ht 0 z0).2
    rwa [add_zero, mul_zero, Complex.cosh_zero, mul_one] at this
  have base0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : deriv (frame p n a T t) (u₀ + ω t) ≠ 0 := by
    intro h0
    have := base t ht
    rw [h0, zero_mul, zero_sub, norm_neg, Complex.norm_ofNat] at this
    linarith
  have htau (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : T / 2 ≤ ‖(T + t : ℂ)‖ := by
    have h1 := norm_sub_norm_le (T : ℂ) (-t)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hT0.le] at h1
    linarith [mem_ball_zero_iff.mp ht]
  have htau0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : (T + t : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (htau t ht))
  -- closeness to the model
  have close (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (s : ℂ) (hs : s ∈ ball (0 : ℂ) (radius K)) :
      ‖shape P a j T ω t s - model δ k s‖ ≤ 64 * (E * x) := by
    obtain ⟨b1, b2, b3, b4⟩ := disc_sizes hK g5 hk0 k2 hs
    obtain ⟨n1, n2⟩ := near t ht s hs
    have hτ0 := htau0 t ht
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    set τ : ℂ := T + t with hτ
    set ζ := line P a j T t + ω t with hζ
    set g := ζ / τ - (a T / T : ℝ) with hg
    have inv : 1 / ‖τ‖ ≤ 2 * (1 / T) := by
      have := one_div_le_one_div_of_le (by positivity) (htau t ht)
      refine this.trans_eq ?_
      field_simp
    have hgn : ‖g‖ ≤ (2 + 2 * q / K) * (2 * (1 / T)) := by
      have e1 : g = (-(δ : ℂ) * t + u₀ + ω t) * (1 / τ) := by
        have hline : ζ = a T - d * t + u₀ + ω t := rfl
        have e2 : (T : ℂ) * ((a T : ℂ) / T) = a T := by field_simp
        rw [hg, hline, hδd, mul_one_div, eq_div_iff hτ0, sub_mul, div_mul_cancel₀ _ hτ0, hτ]
        push_cast
        linear_combination -e2
      rw [e1, norm_mul, norm_div, norm_one]
      refine mul_le_mul ?_ inv (by positivity) (by positivity)
      refine (norm_add₃_le).trans ?_
      have h1 : ‖-(δ : ℂ) * t‖ ≤ 1 * 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul g5 (mem_ball_zero_iff.mp ht).le (norm_nonneg _) zero_le_one
      linarith [(w1 t ht).1]
    have hsτ : ‖s / τ‖ ≤ 2 * (1 / T) := by
      rw [div_eq_mul_one_div, norm_mul, norm_div, norm_one]
      exact (mul_le_of_le_one_left (by positivity) (b1.trans (by norm_num))).trans inv
    have m1 : ‖((ζ + s) / τ + d) - δ‖ ≤ E * x := by
      have e1 : ((ζ + s) / τ + d) - δ = g + s / τ := by
        rw [hg, hδd, add_div]; push_cast; ring
      rw [e1]
      refine ((norm_add_le _ _).trans (add_le_add hgn hsτ)).trans (le_trans (le_of_eq ?_) p3)
      rw [hG]; ring
    have m2 : ‖((ζ * s + s ^ 2 / 2) / τ + d * s) - δ * s‖ ≤ E * x := by
      have e1 : ((ζ * s + s ^ 2 / 2) / τ + d * s) - δ * s = s * (g + s / τ / 2) := by
        rw [hg, hδd]; push_cast; ring
      have h1 : ‖s / τ / 2‖ ≤ 2 * (1 / T) := by
        rw [norm_div, Complex.norm_ofNat]
        linarith [norm_nonneg (s / τ)]
      rw [e1, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (b1.trans (by norm_num))).trans ?_
      refine ((norm_add_le _ _).trans (add_le_add hgn h1)).trans (le_trans (le_of_eq ?_) p3)
      rw [hG]; ring
    have h3 := ratio_close (g4.trans (by norm_num)) m2 m1 n1 n2 (base t ht)
      (b3.trans (by norm_num)) (by rwa [Complex.norm_real]) (b4.trans (by norm_num)) (by
        have := norm_cosh_sub_one_le (b2.trans (by norm_num))
        have h4 := norm_le_norm_add_norm_sub' (Complex.cosh (k * s)) 1
        rw [norm_one] at h4
        linarith)
    refine le_trans (le_of_eq ?_) h3
    congr 1
    rw [shape, model]
    congr 1
    rw [← mul_div_mul_right _ _ hκ0]
    congr 1
    ring
  -- holomorphy
  have hjoint := (h.heat_frame T).joint
  have J1 := joint_differentiableOn hjoint isOpen_univ isOpen_univ
  have J2 := joint_differentiableOn (hjoint.deriv_space isOpen_univ isOpen_univ)
    isOpen_univ isOpen_univ
  have hol : DifferentiableOn ℂ (Function.uncurry (shape P a j T ω))
      (ball 0 1 ×ˢ ball 0 (radius K)) := by
    have o1 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ ω q.1) (ball 0 1 ×ˢ ball 0 (radius K)) :=
      hω.comp differentiableOn_fst fun q hq ↦ hq.1
    have o2 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ line P a j T q.1 + ω q.1)
        (ball 0 1 ×ˢ ball 0 (radius K)) := by
      refine DifferentiableOn.add ?_ o1
      unfold line
      fun_prop
    have o3 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ (q.1, u₀ + ω q.1 + q.2))
        (ball 0 1 ×ˢ ball 0 (radius K)) :=
      differentiableOn_fst.prodMk ((o1.const_add u₀).add differentiableOn_snd)
    have o4 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ (q.1, u₀ + ω q.1))
        (ball 0 1 ×ˢ ball 0 (radius K)) := differentiableOn_fst.prodMk (o1.const_add u₀)
    have o5 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ (T + q.1 : ℂ)) (ball 0 1 ×ˢ ball 0 (radius K)) :=
      differentiableOn_fst.const_add _
    have t5 : ∀ q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (radius K), (T + q.1 : ℂ) ≠ 0 :=
      fun q hq ↦ htau0 q.1 hq.1
    have all (f : ℂ × ℂ → ℂ × ℂ) : MapsTo f (ball 0 1 ×ˢ ball 0 (radius K)) (univ ×ˢ univ) :=
      fun q _ ↦ ⟨mem_univ _, mem_univ _⟩
    have o6 := (J1.comp o3 (all _))
    have o7 := (J2.comp o3 (all _))
    have o8 := (J2.comp o4 (all _))
    have o9 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ (d : ℂ) * q.2) (ball 0 1 ×ˢ ball 0 (radius K)) :=
      differentiableOn_snd.const_mul _
    have quo {f g : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1 ×ˢ ball 0 (radius K)))
        (hg : DifferentiableOn ℂ g (ball 0 1 ×ˢ ball 0 (radius K)))
        (h0 : ∀ q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (radius K), g q ≠ 0) :
        DifferentiableOn ℂ (fun q ↦ f q / g q) (ball 0 1 ×ˢ ball 0 (radius K)) :=
      (hf.mul (hg.inv h0)).congr fun q _ ↦ div_eq_mul_inv _ _
    have o10 : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ q.2 ^ 2 / 2) (ball 0 1 ×ˢ ball 0 (radius K)) := by
      fun_prop
    have o11 := ((quo ((o2.mul differentiableOn_snd).add o10) o5 t5).add o9).cexp
    have o12 := (((quo (o2.add differentiableOn_snd) o5 t5).add_const (d : ℂ)).mul o6).add o7
    exact quo (o11.mul o12) o8 fun q hq ↦ base0 q.1 hq.1
  refine ⟨g5, k1, k2, ω, hω, hol, fun t ht ↦ ⟨(w1 t ht).1.trans ?_, ⟨?_, fun s hs ↦ ?_⟩,
    fun s hs ↦ (close t ht s hs).trans ?_⟩, fun t ht ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hv0
  · exact hol.comp (f := fun s ↦ (t, s)) ((differentiableOn_const t).prodMk differentiableOn_id)
      fun s hs ↦ ⟨ht, hs⟩
  · have h1 := close t ht s hs
    have h2 := model_near hK g5 hk0 k2 hs
    have e1 : shape P a j T ω t s - 1 = (shape P a j T ω t s - model δ k s) + (model δ k s - 1) := by
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hx0
  · have ht1 : (t : ℂ) ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, Complex.norm_real]
    have ht' := abs_lt.mp ht
    exact ⟨w2 t ht, shape_real hP h hT0 (by linarith) (w2 t ht) (w1 t ht1).2.1 (base0 t ht1)
      (hz.zero _ (by linarith))⟩

end MMSE.Two
