import Two.Edge
import Two.Energy
import Two.Rival
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Two laws with common indices, the first with two isolated ends, are equal. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ}

omit [IsFiniteMeasure P] in
theorem edge_right (h : Ends P K) : Edge (posHalf P) K := ⟨h.pos, h.halves.right, h.halves.end_right⟩

omit [IsFiniteMeasure P] in
theorem edge_left (h : Ends P K) : Edge ((negHalf P).map Neg.neg) K := by
  refine ⟨h.pos, ?_, fun c hc ↦ ?_⟩
  · refine (ae_map_iff measurable_neg.aemeasurable
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))).mpr ?_
    filter_upwards [h.halves.left] with x hx
    exact ⟨neg_nonneg.mpr hx.2, neg_le.mpr hx.1⟩
  · rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    have : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi c = Iio (-c) := by ext x; exact lt_neg (a := c) (b := x)
    rw [this]
    exact h.halves.end_left c hc

/-- Both ends are isolated. -/
def Alone (P : Measure ℝ) (K : ℝ) : Prop :=
  ∃ η, 0 < η ∧ η < K ∧ P (Ioo (K - η) K) = 0 ∧ P (Ioo (-K) (-(K - η))) = 0

theorem posHalf_le (P : Measure ℝ) : posHalf P ≤ P := by
  conv_rhs => rw [← half_add_half P]
  exact Measure.le_add_right le_rfl

theorem negHalf_le (P : Measure ℝ) : negHalf P ≤ P := by
  conv_rhs => rw [← half_add_half P]
  exact Measure.le_add_left le_rfl

theorem shift_left (hB : Balance (posHalf P) (negHalf P) K 0 a a') (hP : Ends P K) :
    Tendsto (fun T ↦ -a T / T) atTop (𝓝 0) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have h := hB.tendsto_shift_div.neg
  rw [neg_zero] at h
  exact h.congr fun T ↦ (neg_div _ _).symm

/-- Isolated ends give exponentially small variances. -/
theorem Alone.spread (h : Alone P K) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') : ∃ c C T₁, 0 < c ∧ 0 ≤ C ∧ 1 ≤ T₁ ∧
      ∀ T, T₁ ≤ T → spread (posHalf P) (negHalf P) a T ≤ C * Real.exp (-(c * T)) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  obtain ⟨η, h1, h2, h3, h4⟩ := h
  obtain ⟨c₁, C₁, S₁, hc₁, hC₁, hS₁, b1⟩ := (edge_right hP).isolated hB.tendsto_shift_div h1 h2
    (le_antisymm ((posHalf_le P _).trans h3.le) (zero_le _))
  obtain ⟨c₂, C₂, S₂, hc₂, hC₂, hS₂, b2⟩ := (edge_left hP).isolated (shift_left hB hP) h1 h2 (by
    rw [Measure.map_apply measurable_neg measurableSet_Ioo]
    have : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (K - η) K = Ioo (-K) (-(K - η)) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hx <;>
        constructor <;> linarith [hx.1, hx.2]
    rw [this]
    exact le_antisymm ((negHalf_le P _).trans h4.le) (zero_le _))
  refine ⟨min c₁ c₂, C₁ + C₂, max S₁ S₂, lt_min hc₁ hc₂, by positivity, hS₁.trans (le_max_left _ _),
    fun T hT ↦ ?_⟩
  have hT1 := (le_max_left _ _).trans hT
  have hT0 : 0 ≤ T := by linarith
  have q1 := b1 T hT1
  have q2 := b2 T ((le_max_right _ _).trans hT)
  rw [var_reflect] at q2
  have e1 : Real.exp (-(c₁ * T)) ≤ Real.exp (-(min c₁ c₂ * T)) := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hT0))
  have e2 : Real.exp (-(c₂ * T)) ≤ Real.exp (-(min c₁ c₂ * T)) := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hT0))
  rw [Bounded.Tilt.spread, add_mul]
  exact add_le_add (q1.trans (mul_le_mul_of_nonneg_left e1 hC₁))
    (q2.trans (mul_le_mul_of_nonneg_left e2 hC₂))

/-- A function with an exponentially small derivative is close to its limit. -/
theorem near_limit {f f' : ℝ → ℝ} {c C T₁ L : ℝ} (hc : 0 < c)
    (hf : ∀ T, T₁ ≤ T → HasDerivAt f (f' T) T ∧ |f' T| ≤ C * Real.exp (-(c * T)))
    (hL : Tendsto f atTop (𝓝 L)) (T : ℝ) (hT : T₁ ≤ T) :
    |f T - L| ≤ C / c * Real.exp (-(c * T)) := by
  have hq (T : ℝ) : HasDerivAt (fun T ↦ C / c * Real.exp (-(c * T))) (-(C * Real.exp (-(c * T)))) T := by
    have h1 : HasDerivAt (fun T ↦ -(c * T)) (-c) T := by
      simpa using ((hasDerivAt_id T).const_mul c).neg
    have h2 := (h1.exp).const_mul (C / c)
    convert h2 using 1
    field_simp
  have lim : Tendsto (fun T ↦ C / c * Real.exp (-(c * T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T ↦ -(c * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C / c)
  have key {s : ℝ} (hs : |s| ≤ 1) : s * (f T - L) ≤ C / c * Real.exp (-(c * T)) := by
    have mono : MonotoneOn (fun T ↦ s * f T - C / c * Real.exp (-(c * T))) (Ici T₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₁)
        (f' := fun T ↦ s * f' T - -(C * Real.exp (-(c * T)))) (fun T hT ↦
          (((hf T hT).1.const_mul s).sub (hq T)).continuousAt.continuousWithinAt) ?_ ?_
      · intro T hT
        rw [interior_Ici] at hT
        exact (((hf T (le_of_lt hT)).1.const_mul s).sub (hq T)).hasDerivWithinAt
      · intro T hT
        rw [interior_Ici] at hT
        have h1 := (hf T (le_of_lt hT)).2
        have h2 : |s * f' T| ≤ C * Real.exp (-(c * T)) := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h1
        linarith [(abs_le.mp h2).1]
    have h1 : Tendsto (fun T ↦ s * f T - C / c * Real.exp (-(c * T))) atTop (𝓝 (s * L - 0)) :=
      (hL.const_mul s).sub lim
    have h2 := ge_of_tendsto h1 (by
      filter_upwards [eventually_ge_atTop T] with S hS using mono hT (hT.trans hS) hS)
    linarith
  rw [abs_le]
  constructor
  · linarith [key (s := -1) (by simp)]
  · linarith [key (s := 1) (by simp)]

/-- Exponentially small variances: the parameters converge exponentially fast. -/
theorem fast_params (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    {c C T₀ : ℝ} (hc : 0 < c) (hv : ∀ T, T₀ ≤ T → spread (posHalf P) (negHalf P) a T ≤
      C * Real.exp (-(c * T))) : ∃ C₁ T₁ α, 0 ≤ C₁ ∧ 1 ≤ T₁ ∧ Tendsto a atTop (𝓝 α) ∧ ∀ T, T₁ ≤ T →
        |halfGap (posHalf P) (negHalf P) a T - K| ≤ C₁ * Real.exp (-(c * T)) ∧
        |middle (posHalf P) (negHalf P) a T| ≤ C₁ * Real.exp (-(c * T)) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hB.pos
  set p := posHalf P with hp
  set n := negHalf P with hn
  obtain ⟨S, hS, hl⟩ := hB.late (η := K / 8) (by positivity)
  set S₁ := max (max S T₀) 1 with hS₁
  have s1 : S ≤ S₁ := (le_max_left _ _).trans (le_max_left _ _)
  have s2 : T₀ ≤ S₁ := (le_max_right _ _).trans (le_max_left _ _)
  have s3 : 1 ≤ S₁ := le_max_right _ _
  have hC : 0 ≤ C := by
    have h1 := (hB.spread_nonneg S₁).trans (hv S₁ s2)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  -- the derivatives of the two parameters
  have hd (T : ℝ) (hT : S₁ ≤ T) : ∃ m₁ m₂, HasDerivAt (mean p a) m₁ T ∧ HasDerivAt (mean n a) m₂ T ∧
      |m₁| ≤ 2 * K * (C * Real.exp (-(c * T))) ∧ |m₂| ≤ 2 * K * (C * Real.exp (-(c * T))) := by
    have hT0 : 0 < T := by linarith
    have ha := (hl T (s1.trans hT)).1
    obtain ⟨m₁, h1, h2⟩ := hasDerivAt_mean_abs hB.abs_right hB.shift hB.cont hT0 ha
    obtain ⟨m₂, h3, h4⟩ := hasDerivAt_mean_abs hB.abs_left hB.shift hB.cont hT0 ha
    have h5 := hv T (s2.trans hT)
    rw [Bounded.Tilt.spread] at h5
    have v1 := var_nonneg hB.abs_right a T
    have v2 := var_nonneg hB.abs_left a T
    refine ⟨m₁, m₂, h1, h3, h2.trans ?_, h4.trans ?_⟩
    · exact mul_le_mul (by linarith) (by linarith) v1 (by positivity)
    · exact mul_le_mul (by linarith) (by linarith) v2 (by positivity)
  choose! m₁ m₂ d1 d2 d3 d4 using hd
  have gapd := near_limit (f := halfGap p n a) (f' := fun T ↦ (m₁ T - m₂ T) / 2) (T₁ := S₁)
    (C := 2 * K * C) hc (fun T hT ↦ ⟨((d1 T hT).sub (d2 T hT)).div_const 2, by
      have h1 := d3 T hT
      have h2 := d4 T hT
      have h3 := abs_sub (m₁ T) (m₂ T)
      rw [abs_div, abs_two]
      linarith⟩) hB.tendsto_halfGap
  have midd := near_limit (f := middle p n a) (f' := fun T ↦ (m₁ T + m₂ T) / 2) (T₁ := S₁)
    (C := 2 * K * C) hc (fun T hT ↦ ⟨((d1 T hT).add (d2 T hT)).div_const 2, by
      have h1 := d3 T hT
      have h2 := d4 T hT
      have h3 := abs_add_le (m₁ T) (m₂ T)
      rw [abs_div, abs_two]
      linarith⟩) hB.tendsto_middle
  -- the shift converges
  set D := 2 * K * C / c with hD
  have hD0 : 0 ≤ D := by positivity
  have ha' (T : ℝ) (hT : S₁ ≤ T) : |a' T| ≤ (D + 1 / (2 * K) * C) * Real.exp (-(c * T)) := by
    have hT0 : 0 < T := by linarith
    obtain ⟨-, l2, l3⟩ := hl T (s1.trans hT)
    have l2 := abs_le.mp l2
    have l3 := abs_le.mp l3
    have h1 := hB.abs_velocity hT0 (by linarith)
    have h2 := midd T hT
    rw [sub_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left (hv T (s2.trans hT)) (by positivity : 0 ≤ 1 / (2 * K))
    have e : a' T = (a' T + (mean p a T + mean n a T) / 2) - middle p n a T := by
      rw [middle]; ring
    rw [e, add_mul]
    refine (abs_sub _ _).trans ?_
    rw [Bounded.Tilt.spread] at h3
    linarith
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (f := a) (f' := a') (a := S₁)
    (fun T hT ↦ hB.shift T (by linarith [show S₁ < T from hT])) (by
      refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) S₁).const_mul
        (D + 1 / (2 * K) * C)) ((hB.cont.mono (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
      have := ha' T (le_of_lt hT)
      rwa [Real.norm_eq_abs, neg_mul])
  refine ⟨D, S₁, _, hD0, s3, hlim, fun T hT ↦ ⟨gapd T hT, ?_⟩⟩
  have := midd T hT
  rwa [sub_zero] at this

/-- An exponentially small rate is summed. -/
theorem summed_exp {c T₀ : ℝ} (hc : 0 < c) (hT₀ : 0 ≤ T₀) :
    Summed (fun T ↦ Real.exp (-(c * T))) T₀ := by
  refine ⟨fun T ↦ -(1 / c * Real.exp (-(c * T))), 1 / c, fun T hT ↦ ⟨?_, ?_⟩⟩
  · have h1 : HasDerivAt (fun T ↦ -(c * T)) (-c) T := by
      simpa using ((hasDerivAt_id T).const_mul c).neg
    have h2 := ((h1.exp).const_mul (1 / c)).neg
    convert h2 using 1
    field_simp
  · have h1 : Real.exp (-(c * T)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ c * T := mul_nonneg hc.le (hT₀.trans hT.le)
      linarith
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) h1

theorem tails_out {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) (x : ℝ) (hx : K < |x|) : tails P R x = 0 := by
  rcases lt_abs.mp hx with h | h
  · rw [tails, tail_right hP h, tail_right hR h, sub_zero]
  · rw [tails, tail_left hP (by linarith), tail_left hR (by linarith), sub_self]

set_option maxHeartbeats 1000000 in
/-- **Two isolated ends.** -/
theorem Pair.alone {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {b b' u : ℝ → ℝ} {C T₂ : ℝ} (h : Pair P R K a a' b b' C T₂ u) (hal : Alone P K) (hne : P ≠ R)
    {l : ℕ} {z y : ℝ → ℂ} {C₀ T₀ : ℝ} (hc : Symm.Common P R a b l l z y C₀ T₀) : False := by
  have hK := h.endP.pos
  have hh := height_pos l
  obtain ⟨z', z'', w, w', C₁, T₁, t, -, -, h0⟩ := h.track hc
  obtain ⟨S₀, hS₀, -, -, -, -, hboth⟩ := h.both
  obtain ⟨S₁, hS₁, hgeo⟩ := t.geometry h.endP h.balP
  obtain ⟨D₁, S₂, hD₁, hS₂, -, hrate⟩ := t.coefs h.endP h.balP
  obtain ⟨U, M, S₃, hU, hM, hS₃, hdisc⟩ := t.disc h.endP h.balP
  obtain ⟨j, Ω, c, C₂, S₄, hj, hjl, hc0, hS₄, hwin, hΩ⟩ := h.rival hne t h0
  obtain ⟨c₁, C₃, S₅, hc₁, hC₃, hS₅, hsp⟩ := hal.spread h.endP h.balP
  obtain ⟨C₄, S₆, α, hC₄, hS₆, hα, hpar⟩ := fast_params h.endP h.balP hc₁ hsp
  obtain ⟨D₂, hD₂, hr⟩ := hrate j
  set V := wave volume (tails P R) z z' w with hV
  set ρ := freq j / height l with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (freq_nonneg j) hh.le
  set S := max (max (max S₀ S₁) (max S₂ S₃)) (max S₄ S₆) with hS
  have j0 : S₀ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have j1 : S₁ ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have j2 : S₂ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have j3 : S₃ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have j4 : S₄ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have j6 : S₆ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hTS : T₁ < S := hS₁.trans_le j1
  have hS1 : 1 ≤ S := hS₆.trans j6
  -- the growth of the winning mode
  set κ := ρ * K with hκ
  set L := D₂ + (3 * K * ρ ^ 2 + K) * C₄ with hL
  obtain ⟨M₁, hM₁⟩ := Summed.bound (g := fun T ↦ both₂ P R a b u T + Real.exp (-(c₁ * T))) (T₀ := S)
    (C := L) (f := fun T ↦ Ω T - κ ^ 2 / 2 * T)
    (f' := fun T ↦ heatK z w T * freq j ^ 2 + rate₀ z z' w T - κ ^ 2 / 2)
    ((t.sum.mono hTS.le).add (summed_exp hc₁ (by linarith))) fun T hT ↦ by
      refine ⟨?_, ?_⟩
      · have h1 : HasDerivAt (fun T ↦ κ ^ 2 / 2 * T) (κ ^ 2 / 2) T := by
          simpa using (hasDerivAt_id T).const_mul (κ ^ 2 / 2)
        exact (hΩ T (j4.trans hT.le)).1.sub h1
      have h1 := hr T (j2.trans hT.le)
      obtain ⟨h2, h3⟩ := hpar T (j6.trans hT.le)
      obtain ⟨k1, k2, -⟩ := hgeo T (j1.trans hT.le)
      have h4 := abs_middle_le h.endP h.balP T
      have h5 := (hboth T (j0.trans_lt hT)).1
      set k := halfGap (posHalf P) (negHalf P) a T
      set d := middle (posHalf P) (negHalf P) a T
      set e := Real.exp (-(c₁ * T)) with he
      have he0 : 0 < e := Real.exp_pos _
      have h6 : |(ρ ^ 2 * k ^ 2 - d ^ 2) / 2 - κ ^ 2 / 2| ≤ (3 * K * ρ ^ 2 + K) * C₄ * e := by
        have e1 : (ρ ^ 2 * k ^ 2 - d ^ 2) / 2 - κ ^ 2 / 2 =
            ρ ^ 2 * ((k - K) * (k + K)) / 2 - d * d / 2 := by rw [hκ]; ring
        have h7 : |(k - K) * (k + K)| ≤ C₄ * e * (3 * K) := by
          rw [abs_mul]
          refine mul_le_mul h2 ?_ (abs_nonneg _) (by positivity)
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h8 : |d * d| ≤ K * (C₄ * e) := by
          rw [abs_mul]; exact mul_le_mul h4 h3 (abs_nonneg _) hK.le
        have h9 : |ρ ^ 2 * ((k - K) * (k + K)) / 2| ≤ ρ ^ 2 * (C₄ * e * (3 * K)) / 2 := by
          rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ρ)]
          gcongr
        have h10 : |d * d / 2| ≤ K * (C₄ * e) / 2 := by
          rw [abs_div, abs_two]
          gcongr
        rw [e1]
        refine (abs_sub _ _).trans ((add_le_add h9 h10).trans ?_)
        have : 0 ≤ ρ ^ 2 * (C₄ * e * (3 * K)) := by positivity
        have : 0 ≤ K * (C₄ * e) := by positivity
        linarith
      have e2 : heatK z w T * freq j ^ 2 + rate₀ z z' w T - κ ^ 2 / 2 =
          (heatK z w T * freq j ^ 2 + rate₀ z z' w T - (ρ ^ 2 * k ^ 2 - d ^ 2) / 2) +
          ((ρ ^ 2 * k ^ 2 - d ^ 2) / 2 - κ ^ 2 / 2) := by ring
      beta_reduce
      rw [e2, hL]
      refine (abs_add_le _ _).trans ((add_le_add h1 h6).trans ?_)
      have q1 : 0 ≤ D₂ * e := by positivity
      have q2 : 0 ≤ (3 * K * ρ ^ 2 + K) * C₄ * both₂ P R a b u T := by positivity
      linarith
  obtain ⟨S₇, hS₇⟩ := eventually_atTop.mp ((hwin.eventually (lt_mem_nhds
    (show (1 / 2 : ℝ) < 1 by norm_num))).and (hwin.eventually (gt_mem_nhds
      (show (1 : ℝ) < 2 by norm_num))))
  set S' := max (S + 1) S₇ with hS'
  have r1 : S + 1 ≤ S' := le_max_left _ _
  -- the energy of the transform and the size of the flow
  set f := tails P R with hf
  let E : ℝ → ℝ := fun T ↦ ∫ x in (-1 : ℝ)..1, ‖trans f T (point (mid z w) (half z w) T x)‖ ^ 2
  have fint : Integrable f := (tails_dens hK.le h.endP.bound h.endR.bound).int
  have fout := tails_out h.endP.bound h.endR.bound
  have hentire (T : ℝ) : Continuous fun x : ℝ ↦ trans f T (point (mid z w) (half z w) T x) := by
    refine (trans_differentiable fint fout hK.le T).continuous.comp ?_
    unfold point; fun_prop
  have hVn (T x : ℝ) : ‖V T x‖ = ‖trans f T (point (mid z w) (half z w) T x)‖ *
      Real.exp (-(half z w T * imPart z' T * x ^ 2 / 2)) := by
    rw [hV, wave, seg, norm_mul, norm_gauge, mul_comm]; rfl
  have hVc (T : ℝ) : Continuous fun x ↦ ‖V T x‖ ^ 2 := by
    have : (fun x ↦ ‖V T x‖ ^ 2) = fun x ↦ (‖trans f T (point (mid z w) (half z w) T x)‖ *
      Real.exp (-(half z w T * imPart z' T * x ^ 2 / 2))) ^ 2 := funext fun x ↦ by rw [hVn]
    rw [this]
    have := (hentire T).norm
    fun_prop
  have two (T : ℝ) (hT : S ≤ T) : E T ≤ Real.exp M ^ 2 * Two.size V T ∧
      Two.size V T ≤ Real.exp M ^ 2 * E T := by
    have hg (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) := abs_le.mp ((hdisc T (j3.trans hT)).2 x hx).2
    constructor
    · change ∫ x in (-1 : ℝ)..1, _ ≤ _ * ∫ x in (-1 : ℝ)..1, _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((hentire T).norm.pow 2).intervalIntegrable _ _)
        (((hVc T).const_mul _).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [← mul_pow, hVn]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)
      linarith [(hg x hx).2]
    · change ∫ x in (-1 : ℝ)..1, _ ≤ _ * ∫ x in (-1 : ℝ)..1, _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) ((hVc T).intervalIntegrable _ _)
        ((((hentire T).norm.pow 2).const_mul _).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [← mul_pow, hVn, mul_comm (Real.exp M)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      linarith [(hg x hx).1]
  -- the size
  have sz (T : ℝ) (hT : S' ≤ T) : c ^ 2 * Real.exp (-M₁) ^ 2 / 2 * Real.exp (κ ^ 2 * T) ≤ Two.size V T ∧
      Two.size V T ≤ 2 * (C₂ * Real.exp M₁) ^ 2 * Real.exp (κ ^ 2 * T) := by
    have hTS1 : S + 1 ≤ T := r1.trans hT
    obtain ⟨-, w1, w2, w3⟩ := hΩ T (by linarith)
    obtain ⟨w4, w5⟩ := hS₇ T ((le_max_right _ _).trans hT)
    rw [lt_div_iff₀ w1] at w4
    rw [div_lt_iff₀ w1] at w5
    have hb := abs_le.mp (hM₁ T hTS1)
    have e1 : Real.exp (κ ^ 2 / 2 * T) ^ 2 = Real.exp (κ ^ 2 * T) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have w6 : c * (Real.exp (-M₁) * Real.exp (κ ^ 2 / 2 * T)) ≤ ‖coef (V T) j‖ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0.le) w2
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hb.1])
    have hC₂ : 0 ≤ C₂ := by
      have := (norm_nonneg _).trans w3
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    have w7 : ‖coef (V T) j‖ ≤ C₂ * (Real.exp M₁ * Real.exp (κ ^ 2 / 2 * T)) := by
      refine w3.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hb.2])
    have w8 := pow_le_pow_left₀ (by positivity) w6 2
    have w9 := pow_le_pow_left₀ (norm_nonneg _) w7 2
    rw [← e1]
    constructor <;> nlinarith
  have hMA : Tendsto (mid z w) atTop (𝓝 α) := by
    have h1 : Tendsto (fun T ↦ mid z w T - a T) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T ↦ C₁ * both₂ P R a b u T + ‖w T‖) ?_ ?_
      · filter_upwards [eventually_gt_atTop T₁] with T hT
        have h2 := (Complex.abs_re_le_norm _).trans (t.near T hT)
        have e : (z T - (a T + (height l / halfGap (posHalf P) (negHalf P) a T : ℝ) *
          Complex.I)).re = (z T).re - a T := by simp
        rw [e] at h2
        have e3 : mid z w T - a T = ((z T).re - a T) + (w T).re := by
          rw [mid, Complex.add_re]; ring
        rw [Real.norm_eq_abs, e3]
        exact (abs_add_le _ _).trans (add_le_add h2 (Complex.abs_re_le_norm _))
      · simpa using (t.lim.const_mul C₁).add t.small.norm
    simpa using h1.add hα
  set X := Real.exp M ^ 2 * (2 * (C₂ * Real.exp M₁) ^ 2) with hX
  set Y := Real.exp M ^ 2 * (2 / (c ^ 2 * Real.exp (-M₁) ^ 2)) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have E0 (T : ℝ) : 0 ≤ E T := intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
  refine no_pure_energy (T₀ := S') (C := X + Y) (κ := κ) (α := α) (β := height l / (4 * K))
    (U := 4 * height l / K) (A := mid z w) (b := half z w) fint fout hK (by positivity) hMA
    (by positivity) (fun T hT ↦ ?_) (fun T hT ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨-, -, b1, b2, -⟩ := hgeo T (by linarith)
    exact ⟨b1, b2⟩
  · have h1 := (two T (by linarith)).1
    have h2 := mul_le_mul_of_nonneg_left (sz T hT).2 (by positivity : 0 ≤ Real.exp M ^ 2)
    have h3 : 0 ≤ Y * Real.exp (κ ^ 2 * T) := by positivity
    change E T ≤ _
    rw [add_mul, hX]
    linarith
  · have h1 := (two T (by linarith)).2
    have h2 := (sz T hT).1.trans h1
    change _ ≤ _ * E T
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 2 / (c ^ 2 * Real.exp (-M₁) ^ 2))
    have h4 : 2 / (c ^ 2 * Real.exp (-M₁) ^ 2) * (c ^ 2 * Real.exp (-M₁) ^ 2 / 2 *
        Real.exp (κ ^ 2 * T)) = Real.exp (κ ^ 2 * T) := by
      have := Real.exp_pos (-M₁)
      field_simp
    rw [h4] at h3
    have h5 : 0 ≤ X * E T := mul_nonneg hX0 (E0 T)
    rw [add_mul, hY]
    linarith

end MMSE.Two
