import Match.Late

/-! The size of one side of an equation at late times. -/

noncomputable section
open MeasureTheory Metric Set Filter Real
open scoped Topology
namespace MMSE.Bounded.Tilt

/-- The possible sizes of a side with `c` weights along the times `x`. -/
inductive Side (x : ℕ → ℝ) (s : ℕ → ℝ) : ℕ → Prop
  | zero : (∀ᶠ n in atTop, s n = 0) → Side x s 0
  | one : Tendsto s atTop (𝓝 1) → Side x s 1
  | two : Tendsto s atTop (𝓝 2) → Side x s 2
  | small : Tendsto s atTop (𝓝 0) → (∃ ε > 0, ∀ᶠ n in atTop, ε ≤ x n * s n) → Side x s 2

/-- A nonempty side is not exponentially small. -/
theorem Side.log {x s : ℕ → ℝ} {c : ℕ} (h : Side x s c) (hc : c ≠ 0) (hx : Tendsto x atTop atTop) :
    (∀ᶠ n in atTop, 0 < s n) ∧ Tendsto (fun n ↦ Real.log (s n) / x n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (x n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have hreg {l : ℝ} (hl : 0 < l) (hs : Tendsto s atTop (𝓝 l)) :
      (∀ᶠ n in atTop, 0 < s n) ∧ Tendsto (fun n ↦ Real.log (s n) / x n) atTop (𝓝 0) := by
    refine ⟨hs.eventually (lt_mem_nhds hl), ?_⟩
    simpa [div_eq_mul_inv] using (hs.log hl.ne').mul hinv
  cases h with
  | zero h => exact absurd rfl hc
  | one h => exact hreg one_pos h
  | two h => exact hreg two_pos h
  | small h1 h2 =>
    obtain ⟨ε, hε, h2⟩ := h2
    have hpos : ∀ᶠ n in atTop, 0 < s n := by
      filter_upwards [h2, hx.eventually_gt_atTop 0] with n h3 h4
      exact pos_of_mul_pos_right (hε.trans_le h3) h4.le
    refine ⟨hpos, ?_⟩
    have h3 : Tendsto (fun n ↦ Real.log ε * (x n)⁻¹ - Real.log (x n) / x n) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n ↦ Real.log (x n) / x n) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hx
      simpa using (hinv.const_mul (Real.log ε)).sub h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
    · filter_upwards [h2, hx.eventually_gt_atTop 0, hpos] with n h4 h5 h6
      rw [← div_eq_mul_inv, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ h5.le
      have := Real.log_le_log hε h4
      rw [Real.log_mul h5.ne' h6.ne'] at this
      linarith
    · filter_upwards [h1.eventually (ge_mem_nhds one_pos), hx.eventually_gt_atTop 0, hpos]
        with n h4 h5 h6
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h6.le h4) h5.le

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {K b : ℝ} {a a' : ℝ → ℝ} {x : ℕ → ℝ}
  {z z' : ℝ → ℂ} {j j' : ℤ} {C C' T₁ T₂ : ℝ}

theorem height_sq_ne {j j' : ℤ} (h : j ≠ j') (hp : (-1 : ℂ) ^ j = (-1) ^ j') :
    height j ^ 2 ≠ height j' ^ 2 := by
  intro h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
  · rw [height, height, mul_left_inj' pi_ne_zero, add_left_inj, Int.cast_inj] at h2
    exact h h2
  · have h3 : j = -1 - j' := by
      rw [height, height, ← neg_mul, mul_left_inj' pi_ne_zero] at h2
      have : (j : ℝ) = ((-1 - j' : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h4 : (-1 : ℂ) ^ j = -(-1) ^ j' := by
      rw [h3, zpow_sub₀ (by norm_num), zpow_neg_one]
      rcases Int.even_or_odd j' with h5 | h5
      · rw [h5.neg_one_zpow]; norm_num
      · rw [h5.neg_one_zpow]; norm_num
    rw [hp] at h4
    have h5 : (-1 : ℂ) ^ j' ≠ 0 := zpow_ne_zero _ (by norm_num)
    exact h5 (self_eq_neg.mp h4)

/-- The weight of a zero divided by the common size. -/
def scaled (ρ : Measure ℝ) (a : ℝ → ℝ) (z : ℝ → ℂ) (T : ℝ) : ℂ :=
  weight ρ T (z T) / Balance.bigB (posHalf ρ) (negHalf ρ) a T

theorem Follows.scaled_near [NeZero (posHalf ρ)] (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    (hz : Follows ρ a z j C T₁) (hx : Tendsto x atTop atTop)
    (hv : Tendsto (fun n ↦ x n * spread (posHalf ρ) (negHalf ρ) a (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n * ‖scaled ρ a z (x n) - Balance.phase (posHalf ρ) (negHalf ρ) a j (x n)‖)
      atTop (𝓝 0) := by
  refine squeeze_zero' ((hx.eventually_ge_atTop 0).mono fun n hn ↦ mul_nonneg hn (norm_nonneg _))
    ?_ (by simpa using hv.const_mul C)
  filter_upwards [hx.eventually_ge_atTop T₁, hx.eventually_ge_atTop 0,
    hx.eventually (h.tendsto_halfGap.eventually (lt_mem_nhds h.pos))] with n h1 h2 h3
  obtain ⟨e, he, hw⟩ := hz.weight (x n) h1
  have hB : (Balance.bigB (posHalf ρ) (negHalf ρ) a (x n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (h.bigB_pos h3).ne'
  rw [scaled, hw, mul_div_cancel_left₀ _ hB, add_sub_cancel_left]
  calc _ ≤ x n * (C * spread (posHalf ρ) (negHalf ρ) a (x n)) := by gcongr
    _ = _ := by ring

variable [NeZero (posHalf ρ)] [NeZero (negHalf ρ)]

theorem Follows.tendsto_scaled (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    (hz : Follows ρ a z j C T₁) (hx : Tendsto x atTop atTop)
    (hv : Tendsto (fun n ↦ x n * spread (posHalf ρ) (negHalf ρ) a (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ scaled ρ a z (x n)) atTop (𝓝 ((-1) ^ j * Complex.I)) := by
  have h1 : Tendsto (fun n ↦ scaled ρ a z (x n) -
      Balance.phase (posHalf ρ) (negHalf ρ) a j (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hz.scaled_near h hx hv)
    filter_upwards [hx.eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left (norm_nonneg _) hn
  have h2 := h1.add ((h.tendsto_phase j).comp hx)
  simpa using h2

omit [NeZero (negHalf ρ)] in
/-- The first correction to the modulus of a weight. -/
theorem Follows.tendsto_norm_scaled (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    (hz : Follows ρ a z j C T₁) (hx : Tendsto x atTop atTop)
    (hv : Tendsto (fun n ↦ x n * spread (posHalf ρ) (negHalf ρ) a (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n * (‖scaled ρ a z (x n)‖ - 1)) atTop (𝓝 (-(height j ^ 2 / (2 * K ^ 2)))) := by
  have h1 := (h.tendsto_norm_phase j).comp hx
  have h2 : Tendsto (fun n ↦ x n * (‖scaled ρ a z (x n)‖ -
      ‖Balance.phase (posHalf ρ) (negHalf ρ) a j (x n)‖)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hz.scaled_near h hx hv)
    filter_upwards [hx.eventually_ge_atTop 0] with n hn
    rw [norm_mul, Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hn
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun n ↦ ?_
  simp only [Function.comp]
  ring

/-- Two different indices do not cancel completely. -/
theorem Follows.difference (h : Balance (posHalf ρ) (negHalf ρ) K b a a')
    (hz : Follows ρ a z j C T₁) (hz' : Follows ρ a z' j' C' T₂) (hj : j ≠ j')
    (hx : Tendsto x atTop atTop)
    (hv : Tendsto (fun n ↦ x n * spread (posHalf ρ) (negHalf ρ) a (x n)) atTop (𝓝 0)) :
    Side x (fun n ↦ ‖scaled ρ a z (x n) - scaled ρ a z' (x n)‖) 2 := by
  have hK := h.pos
  have h1 := ((hz.tendsto_scaled h hx hv).sub (hz'.tendsto_scaled h hx hv)).norm
  have hunit (k : ℤ) : (-1 : ℂ) ^ k = 1 ∨ (-1 : ℂ) ^ k = -1 := by
    rcases Int.even_or_odd k with h5 | h5
    · exact Or.inl h5.neg_one_zpow
    · exact Or.inr h5.neg_one_zpow
  by_cases hp : (-1 : ℂ) ^ j = (-1) ^ j'
  · rw [hp, sub_self, norm_zero] at h1
    refine Side.small h1 ?_
    have hne := height_sq_ne hj hp
    have h2 := ((hz.tendsto_norm_scaled h hx hv).sub (hz'.tendsto_norm_scaled h hx hv)).abs
    have hd : 0 < |-(height j ^ 2 / (2 * K ^ 2)) - -(height j' ^ 2 / (2 * K ^ 2))| := by
      rw [abs_pos, sub_ne_zero, ne_eq, neg_inj, div_left_inj' (by positivity)]
      exact hne
    refine ⟨_, half_pos hd, ?_⟩
    filter_upwards [h2.eventually (lt_mem_nhds (half_lt_self hd)), hx.eventually_ge_atTop 0]
      with n h3 h4
    refine h3.le.trans ?_
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg h4]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) h4
  · refine Side.two ?_
    have e : ‖(-1 : ℂ) ^ j * Complex.I - (-1) ^ j' * Complex.I‖ = 2 := by
      rw [← sub_mul, norm_mul, Complex.norm_I, mul_one]
      rcases hunit j with h5 | h5 <;> rcases hunit j' with h6 | h6
      · exact absurd (h5.trans h6.symm) hp
      · rw [h5, h6, sub_neg_eq_add, one_add_one_eq_two, Complex.norm_ofNat]
      · rw [h5, h6]; norm_num
      · exact absurd (h5.trans h6.symm) hp
    rwa [e] at h1

end MMSE.Bounded.Tilt
