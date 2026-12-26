import Two.Alone

/-! An end that is not isolated: the variances are not exponentially small and change slowly. One
scalar equation with a slowly varying force. -/

noncomputable section
open MeasureTheory Real Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

section var
variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ] {K b : ℝ} {α α' : ℝ → ℝ}

/-- The normalized third absolute moment. -/
def third (μ : Measure ℝ) (α : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ x, |x - mean μ α T| ^ 3 * exp (psi α T x) ∂μ) / mom μ α 0 T

/-- The derivative of the variance is of third order. -/
theorem hasDerivAt_var_third (hK : ∀ᵐ x ∂μ, |x| ≤ K) (hα : ∀ t, b < t → HasDerivAt α (α' t) t)
    (hα' : ContinuousOn α' (Ioi b)) {t A : ℝ} (ht : b < t) (hA : |α' t| ≤ A) :
    ∃ v', HasDerivAt (var μ α) v' t ∧ |v'| ≤ (K + A) * third μ α t + var μ α t ^ 2 / 2 := by
  have h0 := mom_zero_pos hK α t
  have hm := abs_mean_le hK α t
  have hd (j : ℕ) := hasDerivAt_mom (μ := μ) hK hα hα' j ht
  have hdm : HasDerivAt (mean μ α) _ t := (hd 1).div (hd 0) h0.ne'
  refine ⟨_, ((hd 2).div (hd 0) h0.ne').sub (hdm.pow 2), ?_⟩
  set m := mean μ α t with hmdef
  set β := α' t
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hm
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  set Q := (∫ x, ((x - m) ^ 2 * ((x - m) * ((x + m) / 2 + β))) * exp (psi α t x) ∂μ) /
    mom μ α 0 t with hQ
  have hQb : |Q| ≤ (K + A) * third μ α t := by
    rw [hQ, third, ← hmdef, abs_div, abs_of_pos h0, ← mul_div_assoc, div_le_div_iff_of_pos_right h0,
      ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_cont hK (by have := continuous_psi α t; fun_prop)).abs
      (integrable_cont hK (by have := continuous_psi α t; fun_prop)) ?_)
    filter_upwards [hK] with x hx
    have e2 : |(x + m) / 2 + β| ≤ K + A := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hA)
      rw [abs_le] at hx hm ⊢; constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_pow]
    calc |x - m| ^ 2 * (|x - m| * |(x + m) / 2 + β|) * exp (psi α t x)
        ≤ |x - m| ^ 2 * (|x - m| * (K + A)) * exp (psi α t x) := by gcongr
      _ = _ := by ring
  let c : ℕ → ℝ := fun j ↦ match j with
    | 0 => -(m ^ 4 / 2) - β * m ^ 3
    | 1 => 3 * β * m ^ 2 + m ^ 3
    | 2 => -(3 * β * m)
    | 3 => β - m
    | _ => 1 / 2
  have hQm : Q = (∑ j ∈ Finset.range 5, c j * mom μ α j t) / mom μ α 0 t := by
    rw [hQ, ← integral_poly hK α t c 5]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
    ring
  have h1 : mom μ α 1 t = m * mom μ α 0 t := by rw [hmdef, mean, div_mul_cancel₀ _ h0.ne']
  refine le_trans (b := |Q - var μ α t ^ 2 / 2|) (le_of_eq ?_) ?_
  · congr 1
    rw [hQm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, var, ← hmdef, zero_add]
    rw [h1]
    field_simp
    ring
  · refine (abs_sub _ _).trans (add_le_add hQb (le_of_eq (abs_of_nonneg (by positivity))))

end var

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ}

omit [IsFiniteMeasure P] in
/-- If one end is not isolated, one of the halves has an end that is not isolated. -/
theorem wide_half (hP : Ends P K) (h : ¬ Alone P K) :
    (∀ η, 0 < η → η < K → 0 < posHalf P (Ioo (K - η) K)) ∨
      ∀ η, 0 < η → η < K → 0 < ((negHalf P).map Neg.neg) (Ioo (K - η) K) := by
  by_contra! hcon
  obtain ⟨⟨η₁, h1, h2, h3⟩, η₂, h4, h5, h6⟩ := hcon
  refine h ⟨min η₁ η₂, lt_min h1 h4, (min_le_left _ _).trans_lt h2, ?_, ?_⟩
  · have e : P (Ioo (K - min η₁ η₂) K) = posHalf P (Ioo (K - min η₁ η₂) K) +
        negHalf P (Ioo (K - min η₁ η₂) K) := by rw [← Measure.add_apply, half_add_half]
    have e1 : posHalf P (Ioo (K - min η₁ η₂) K) = 0 := measure_mono_null
      (Ioo_subset_Ioo_left (by linarith [min_le_left η₁ η₂])) (le_antisymm h3 (zero_le _))
    have e2 : negHalf P (Ioo (K - min η₁ η₂) K) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hP.halves.left] with x hx hx2
      linarith [hx.2, hx2.1, min_le_left η₁ η₂]
    rw [e, e1, e2, add_zero]
  · have pre (η : ℝ) : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (K - η) K = Ioo (-K) (-(K - η)) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hx <;>
        constructor <;> linarith [hx.1, hx.2]
    rw [Measure.map_apply measurable_neg measurableSet_Ioo, pre] at h6
    have e : P (Ioo (-K) (-(K - min η₁ η₂))) = posHalf P (Ioo (-K) (-(K - min η₁ η₂))) +
        negHalf P (Ioo (-K) (-(K - min η₁ η₂))) := by rw [← Measure.add_apply, half_add_half]
    have e1 : negHalf P (Ioo (-K) (-(K - min η₁ η₂))) = 0 := measure_mono_null
      (Ioo_subset_Ioo_right (by linarith [min_le_right η₁ η₂])) (le_antisymm h6 (zero_le _))
    have e2 : posHalf P (Ioo (-K) (-(K - min η₁ η₂))) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hP.halves.right] with x hx hx2
      linarith [hx.1, hx2.2, min_le_left η₁ η₂]
    rw [e, e1, e2, add_zero]

/-- **The variances are not exponentially small.** -/
theorem spread_wide (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (h : ¬ Alone P K) {ε : ℝ} (hε : 0 < ε) : ∃ c T₁, 0 < c ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      c * exp (-(ε * T)) ≤ spread (posHalf P) (negHalf P) a T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  rcases wide_half hP h with h1 | h1
  · obtain ⟨c, T₁, hc, hT₁, hv⟩ := (edge_right hP).wide hB.tendsto_shift_div h1 hε
    refine ⟨c, T₁, hc, hT₁, fun T hT ↦ (hv T hT).trans ?_⟩
    rw [Bounded.Tilt.spread]
    linarith [var_nonneg hB.abs_left a T]
  · obtain ⟨c, T₁, hc, hT₁, hv⟩ := (edge_left hP).wide (shift_left hB hP) h1 hε
    refine ⟨c, T₁, hc, hT₁, fun T hT ↦ (hv T hT).trans ?_⟩
    rw [var_reflect, Bounded.Tilt.spread]
    linarith [var_nonneg hB.abs_right a T]

/-- Exponentially small terms are small compared with the variances. -/
theorem exp_small (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (h : ¬ Alone P K) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ T₁, 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      exp (-(c * T)) ≤ ε * spread (posHalf P) (negHalf P) a T := by
  obtain ⟨c₀, S, hc₀, hS, hv⟩ := spread_wide hP hB h (half_pos hc)
  have lim : Tendsto (fun T ↦ exp (-(c / 2 * T))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (half_pos hc)))
  obtain ⟨S', hS'⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds
    (show 0 < ε * c₀ by positivity)))
  refine ⟨max S S', hS.trans (le_max_left _ _), fun T hT ↦ ?_⟩
  have h1 := hv T ((le_max_left _ _).trans hT)
  have h2 := hS' T ((le_max_right _ _).trans hT)
  have h3 := exp_pos (-(c / 2 * T))
  have e : exp (-(c * T)) = exp (-(c / 2 * T)) * exp (-(c / 2 * T)) := by
    rw [← exp_add]; congr 1; ring
  rw [e]
  calc _ ≤ ε * c₀ * exp (-(c / 2 * T)) := mul_le_mul_of_nonneg_right h2.le h3.le
    _ = ε * (c₀ * exp (-(c / 2 * T))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hε.le

theorem third_reflect (μ : Measure ℝ) (α : ℝ → ℝ) (T : ℝ) :
    third (μ.map Neg.neg) (fun s ↦ -α s) T = third μ α T := by
  have h : ∫ x, |x - -mean μ α T| ^ 3 * exp (psi (fun s ↦ -α s) T x) ∂(μ.map Neg.neg) =
      ∫ x, |-x - -mean μ α T| ^ 3 * exp (psi (fun s ↦ -α s) T (-x)) ∂μ :=
    (Homeomorph.neg ℝ).measurableEmbedding.integral_map
      (fun x ↦ |x - -mean μ α T| ^ 3 * exp (psi (fun s ↦ -α s) T x))
  rw [third, third, mean_reflect, mom_reflect, h, pow_zero, one_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  have e1 : -x - -mean μ α T = -(x - mean μ α T) := by ring
  have e2 : psi (fun s ↦ -α s) T (-x) = psi α T x := by unfold psi; ring
  rw [e1, abs_neg, e2]

/-- **The third moments are small compared with the variances.** -/
theorem third_small (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (h : ¬ Alone P K) {ε : ℝ} (hε : 0 < ε) : ∃ T₁, 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      third (posHalf P) a T + third (negHalf P) a T ≤
        ε * spread (posHalf P) (negHalf P) a T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  obtain ⟨c₁, C₁, S₁, hc₁, hC₁, hS₁, h1⟩ := (edge_right hP).third hB.tendsto_shift_div
    hB.mean_right (half_pos hε)
  have hm : Tendsto (mean ((negHalf P).map Neg.neg) fun s ↦ -a s) atTop (𝓝 K) := by
    have h2 := hB.mean_left.neg
    rw [neg_neg] at h2
    exact h2.congr fun T ↦ (mean_reflect _ _ _).symm
  obtain ⟨c₂, C₂, S₂, hc₂, hC₂, hS₂, h2⟩ := (edge_left hP).third (shift_left hB hP) hm (half_pos hε)
  obtain ⟨S₃, hS₃, h3⟩ := exp_small hP hB h hc₁ (show 0 < ε / (4 * (C₁ + 1)) by positivity)
  obtain ⟨S₄, hS₄, h4⟩ := exp_small hP hB h hc₂ (show 0 < ε / (4 * (C₂ + 1)) by positivity)
  refine ⟨max (max S₁ S₂) (max S₃ S₄), hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := hT
  have q1 := h1 T i1
  have q2 := h2 T i2
  change third _ _ T ≤ _ at q1
  change third _ _ T ≤ _ at q2
  rw [third_reflect, var_reflect] at q2
  have hv0 := hB.spread_nonneg T
  have use {C e : ℝ} (hC : 0 ≤ C) (he : e ≤ ε / (4 * (C + 1)) * spread (posHalf P) (negHalf P) a T) :
      C * e ≤ ε / 4 * spread (posHalf P) (negHalf P) a T := by
    refine (mul_le_mul_of_nonneg_left he hC).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have q3 := use hC₁ (h3 T i3)
  have q4 := use hC₂ (h4 T i4)
  have e : spread (posHalf P) (negHalf P) a T = var (posHalf P) a T + var (negHalf P) a T := rfl
  rw [e] at q3 q4 ⊢
  linarith

/-- **The variances change slowly.** -/
theorem spread_slow (hP : Ends P K) (hB : Balance (posHalf P) (negHalf P) K 0 a a')
    (h : ¬ Alone P K) {ε : ℝ} (hε : 0 < ε) : ∃ T₁, 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      ∃ v', HasDerivAt (spread (posHalf P) (negHalf P) a) v' T ∧
        |v'| ≤ ε * spread (posHalf P) (negHalf P) a T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hP.pos
  obtain ⟨S₁, hS₁, hl⟩ := hB.late (η := K) hK
  obtain ⟨S₂, hS₂, h2⟩ := third_small hP hB h (show 0 < ε / (4 * K) by positivity)
  obtain ⟨S₃, h3⟩ := eventually_atTop.mp (hB.tendsto_spread.eventually (gt_mem_nhds hε))
  refine ⟨max S₁ (max S₂ S₃), hS₂.trans ((le_max_left _ _).trans (le_max_right _ _)), fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨i1, i2, i3⟩ := hT
  have hT0 : 0 < T := hS₁.trans_le i1
  have ha := (hl T i1).1
  obtain ⟨v₁, d1, b1⟩ := hasDerivAt_var_third hB.abs_right hB.shift hB.cont hT0 ha
  obtain ⟨v₂, d2, b2⟩ := hasDerivAt_var_third hB.abs_left hB.shift hB.cont hT0 ha
  refine ⟨v₁ + v₂, d1.add d2, ?_⟩
  have q1 := h2 T i2
  have q2 := h3 T i3
  have w1 := var_nonneg hB.abs_right a T
  have w2 := var_nonneg hB.abs_left a T
  have e : spread (posHalf P) (negHalf P) a T = var (posHalf P) a T + var (negHalf P) a T := rfl
  rw [e] at q1 q2 ⊢
  set x := var (posHalf P) a T
  set y := var (negHalf P) a T
  have q3 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 2 * K)
  have e2 : 2 * K * (ε / (4 * K) * (x + y)) = ε / 2 * (x + y) := by field_simp; ring
  rw [e2] at q3
  have q4 : x ^ 2 / 2 + y ^ 2 / 2 ≤ ε / 2 * (x + y) := by nlinarith
  refine (abs_add_le _ _).trans ?_
  linarith

/-! One scalar equation. -/

/-- A primitive of a rate that is at least `γ₀`. -/
theorem primitive_ge {γ Γ : ℝ → ℝ} {γ₀ T₀ : ℝ} (hΓ : ∀ T, T₀ ≤ T → HasDerivAt Γ (γ T) T)
    (h1 : ∀ T, T₀ ≤ T → γ₀ ≤ γ T) {T : ℝ} (hT : T₀ ≤ T) : Γ T₀ + γ₀ * (T - T₀) ≤ Γ T := by
  have hd (T : ℝ) (hT : T₀ ≤ T) : HasDerivAt (fun T ↦ Γ T - γ₀ * T) (γ T - γ₀) T := by
    have h2 : HasDerivAt (fun T ↦ γ₀ * T) γ₀ T := by simpa using (hasDerivAt_id T).const_mul γ₀
    exact (hΓ T hT).sub h2
  have mono : MonotoneOn (fun T ↦ Γ T - γ₀ * T) (Ici T₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
      (fun T hT ↦ (hd T hT).continuousAt.continuousWithinAt)
      (fun T hT ↦ (hd T (interior_subset hT)).hasDerivWithinAt)
      fun T hT ↦ sub_nonneg.mpr (h1 T (interior_subset hT))
  have := mono self_mem_Ici hT hT
  beta_reduce at this
  linarith

/-- **The unstable equation.** A bounded solution is of the size of the force. -/
theorem unstable {x γ f δ δ' Γ : ℝ → ℝ} {γ₀ ε M T₀ : ℝ} (hε0 : 0 ≤ ε) (hε : ε < γ₀)
    (hx : ∀ T, T₀ ≤ T → HasDerivAt x (γ T * x T + f T) T)
    (hΓ : ∀ T, T₀ ≤ T → HasDerivAt Γ (γ T) T) (h1 : ∀ T, T₀ ≤ T → γ₀ ≤ γ T)
    (hf : ∀ T, T₀ ≤ T → |f T| ≤ δ T)
    (hδ : ∀ T, T₀ ≤ T → HasDerivAt δ (δ' T) T ∧ |δ' T| ≤ ε * δ T)
    (hb : ∀ T, T₀ ≤ T → |x T| ≤ M ∧ δ T ≤ M) (T : ℝ) (hT : T₀ ≤ T) :
    |x T| ≤ δ T / (γ₀ - ε) := by
  have hγ : 0 < γ₀ := hε0.trans_lt hε
  have hg : 0 < γ₀ - ε := sub_pos.mpr hε
  set B := 1 / (γ₀ - ε) with hB
  have hB0 : 0 < B := by positivity
  have hBg : B * (γ₀ - ε) = 1 := one_div_mul_cancel hg.ne'
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb T₀ le_rfl).1
  have hδ0 (T : ℝ) (hT : T₀ ≤ T) : 0 ≤ δ T := (abs_nonneg _).trans (hf T hT)
  have lim : Tendsto (fun T ↦ exp (-Γ T) * (M + B * M)) atTop (𝓝 0) := by
    have h2 : Tendsto Γ atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (Γ T₀)
        ((tendsto_atTop_add_const_right _ (-T₀) tendsto_id).const_mul_atTop hγ))
      filter_upwards [eventually_ge_atTop T₀] with T hT using primitive_ge hΓ h1 hT
    simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)).mul_const (M + B * M)
  have key {s : ℝ} (hs : |s| = 1) : s * x T ≤ B * δ T := by
    set H : ℝ → ℝ := fun T ↦ exp (-Γ T) * (s * x T - B * δ T) with hH
    have hd (T : ℝ) (hT : T₀ ≤ T) : HasDerivAt H
        (exp (-Γ T) * (s * f T + B * (γ T * δ T - δ' T))) T := by
      have h2 := ((hΓ T hT).neg.exp).mul (((hx T hT).const_mul s).sub ((hδ T hT).1.const_mul B))
      refine h2.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    have mono : MonotoneOn H (Ici T₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
        (fun T hT ↦ (hd T hT).continuousAt.continuousWithinAt)
        (fun T hT ↦ (hd T (interior_subset hT)).hasDerivWithinAt) fun T hT ↦ ?_
      have hT' : T₀ ≤ T := interior_subset hT
      refine mul_nonneg (exp_pos _).le ?_
      have h2 : -(δ T) ≤ s * f T := by
        have h3 : |s * f T| ≤ δ T := by rw [abs_mul, hs, one_mul]; exact hf T hT'
        exact (abs_le.mp h3).1
      have h3 := (abs_le.mp (hδ T hT').2).2
      have h4 := mul_le_mul_of_nonneg_right (h1 T hT') (hδ0 T hT')
      have h5 : B * ((γ₀ - ε) * δ T) ≤ B * (γ T * δ T - δ' T) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0.le
      rw [← mul_assoc, hBg, one_mul] at h5
      linarith
    have h2 : Tendsto H atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [eventually_ge_atTop T₀] with T hT
      rw [hH, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (exp_pos _).le
      · rw [abs_mul, hs, one_mul]; exact (hb T hT).1
      · rw [abs_mul, abs_of_pos hB0, abs_of_nonneg (hδ0 T hT)]
        exact mul_le_mul_of_nonneg_left (hb T hT).2 hB0.le
    have h3 : H T ≤ 0 := ge_of_tendsto h2 (by
      filter_upwards [eventually_ge_atTop T] with S hS using mono hT (hT.trans hS) hS)
    have h4 : s * x T - B * δ T ≤ 0 := by
      by_contra! h5
      exact absurd h3 (not_le.mpr (mul_pos (exp_pos _) h5))
    linarith
  have e : δ T / (γ₀ - ε) = B * δ T := by rw [hB]; ring
  rw [e, abs_le]
  constructor
  · linarith [key (s := -1) (by simp)]
  · linarith [key (s := 1) (by simp)]

/-- **The stable equation.** The solution forgets its initial value. -/
theorem stable {x γ f δ δ' Γ : ℝ → ℝ} {γ₀ ε T₀ : ℝ} (hε : ε < γ₀)
    (hx : ∀ T, T₀ ≤ T → HasDerivAt x (-(γ T) * x T + f T) T)
    (hΓ : ∀ T, T₀ ≤ T → HasDerivAt Γ (γ T) T) (h1 : ∀ T, T₀ ≤ T → γ₀ ≤ γ T)
    (hf : ∀ T, T₀ ≤ T → |f T| ≤ δ T)
    (hδ : ∀ T, T₀ ≤ T → HasDerivAt δ (δ' T) T ∧ |δ' T| ≤ ε * δ T) (T : ℝ) (hT : T₀ ≤ T) :
    |x T| ≤ δ T / (γ₀ - ε) + |x T₀| * exp (-(γ₀ * (T - T₀))) := by
  have hg : 0 < γ₀ - ε := sub_pos.mpr hε
  set B := 1 / (γ₀ - ε) with hB
  have hB0 : 0 < B := by positivity
  have hBg : B * (γ₀ - ε) = 1 := one_div_mul_cancel hg.ne'
  have hδ0 (T : ℝ) (hT : T₀ ≤ T) : 0 ≤ δ T := (abs_nonneg _).trans (hf T hT)
  have key {s : ℝ} (hs : |s| = 1) :
      s * x T ≤ B * δ T + |x T₀| * exp (-(γ₀ * (T - T₀))) := by
    set H : ℝ → ℝ := fun T ↦ exp (Γ T) * (s * x T - B * δ T) with hH
    have hd (T : ℝ) (hT : T₀ ≤ T) : HasDerivAt H
        (exp (Γ T) * (s * f T - B * (γ T * δ T + δ' T))) T := by
      have h2 := ((hΓ T hT).exp).mul (((hx T hT).const_mul s).sub ((hδ T hT).1.const_mul B))
      refine h2.congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    have anti : AntitoneOn H (Ici T₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₀)
        (fun T hT ↦ (hd T hT).continuousAt.continuousWithinAt)
        (fun T hT ↦ (hd T (interior_subset hT)).hasDerivWithinAt) fun T hT ↦ ?_
      have hT' : T₀ ≤ T := interior_subset hT
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      have h2 : s * f T ≤ δ T := by
        have h3 : |s * f T| ≤ δ T := by rw [abs_mul, hs, one_mul]; exact hf T hT'
        exact (abs_le.mp h3).2
      have h3 := (abs_le.mp (hδ T hT').2).1
      have h4 := mul_le_mul_of_nonneg_right (h1 T hT') (hδ0 T hT')
      have h5 : B * ((γ₀ - ε) * δ T) ≤ B * (γ T * δ T + δ' T) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0.le
      rw [← mul_assoc, hBg, one_mul] at h5
      linarith
    have h2 : exp (Γ T) * (s * x T - B * δ T) ≤ exp (Γ T₀) * |x T₀| := by
      refine (anti self_mem_Ici hT hT).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      have h3 : s * x T₀ ≤ |x T₀| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hs, one_mul]
      have h4 := mul_nonneg hB0.le (hδ0 T₀ le_rfl)
      linarith
    have h3 : exp (Γ T₀) ≤ exp (Γ T) * exp (-(γ₀ * (T - T₀))) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [primitive_ge hΓ h1 hT])
    have h4 : s * x T - B * δ T ≤ exp (-(γ₀ * (T - T₀))) * |x T₀| := by
      refine le_of_mul_le_mul_left (h2.trans ?_) (exp_pos (Γ T))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    linarith
  have e : δ T / (γ₀ - ε) = B * δ T := by rw [hB]; ring
  rw [e, abs_le]
  constructor
  · linarith [key (s := -1) (by simp)]
  · linarith [key (s := 1) (by simp)]

end MMSE.Two
