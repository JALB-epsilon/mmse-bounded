import Two.Share

/-! A flow that is small compared with the mode `i` is won by a lower mode, and its size is known
up to constants. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

/-- A rate with a bounded primitive after `T₀`. -/
def Summed (u : ℝ → ℝ) (T₀ : ℝ) : Prop :=
  ∃ (E : ℝ → ℝ) (B : ℝ), ∀ T, T₀ < T → HasDerivAt E (u T) T ∧ |E T| ≤ B

theorem Summed.mono {u : ℝ → ℝ} {T₀ T₁ : ℝ} (h : Summed u T₀) (h1 : T₀ ≤ T₁) : Summed u T₁ := by
  obtain ⟨E, B, hE⟩ := h
  exact ⟨E, B, fun T hT ↦ hE T (h1.trans_lt hT)⟩

theorem Summed.add {u v : ℝ → ℝ} {T₀ : ℝ} (hu : Summed u T₀) (hv : Summed v T₀) :
    Summed (fun T ↦ u T + v T) T₀ := by
  obtain ⟨E, B, hE⟩ := hu
  obtain ⟨F, D, hF⟩ := hv
  exact ⟨fun T ↦ E T + F T, B + D, fun T hT ↦ ⟨(hE T hT).1.add (hF T hT).1,
    (abs_add_le _ _).trans (add_le_add (hE T hT).2 (hF T hT).2)⟩⟩

theorem Summed.const_mul {u : ℝ → ℝ} {T₀ : ℝ} (hu : Summed u T₀) (c : ℝ) :
    Summed (fun T ↦ c * u T) T₀ := by
  obtain ⟨E, B, hE⟩ := hu
  refine ⟨fun T ↦ c * E T, |c| * B, fun T hT ↦ ⟨(hE T hT).1.const_mul c, ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hE T hT).2 (abs_nonneg c)

/-- An integrable continuous rate has a bounded primitive. -/
theorem Summed.of_integrable {u : ℝ → ℝ} {T₀ : ℝ} (hi : IntegrableOn u (Ioi T₀))
    (hc : ContinuousOn u (Ioi T₀)) : Summed u T₀ := by
  refine ⟨fun T ↦ ∫ t in T₀..T, u t, ∫ t in Ioi T₀, |u t|, fun T hT ↦ ⟨?_, ?_⟩⟩
  · refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (Ioi_mem_nhds hT))
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact hi.mono_set Ioc_subset_Ioi_self
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi T hT
  · change |∫ t in T₀..T, u t| ≤ _
    rw [intervalIntegral.integral_of_le hT.le]
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_set hi.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall Ioc_subset_Ioi_self)

namespace Flow

variable {V V' Vx Vxx p : ℝ → ℝ → ℂ} {κ p₀ q₁ q₂ ε : ℝ → ℝ} {T₀ T κ₀ : ℝ}

/-- One component is at most the energy. -/
theorem sq_coef_le (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) {j : ℕ} (hj : 1 ≤ j) :
    ‖coef (V T) j‖ ^ 2 ≤ size V T := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact le_hasSum (parseval (h.cont_V hT)) k fun _ _ ↦ by positivity

/-- **The exact size of a flow with a winning mode.** -/
theorem winner_size (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hE : ∀ T, T₀ < T → 0 < size V T)
    {j : ℕ} (hw : Tendsto (fun T ↦ ‖coef (V T) j‖ ^ 2 / size V T) atTop (𝓝 1)) {Ω : ℝ → ℝ}
    (hΩ : ∀ T, T₀ < T → HasDerivAt Ω (κ T * freq j ^ 2 + p₀ T) T)
    (hs : Summed (slack q₁ q₂ ε j) T₀) : ∃ c C T₁, 0 < c ∧ 0 < C ∧ T₀ < T₁ ∧ ∀ T, T₁ ≤ T →
      c * exp (Ω T) ≤ ‖coef (V T) j‖ ∧ ‖coef (V T) j‖ ≤ C * exp (Ω T) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((h.winner_near hE hw).and (eventually_gt_atTop T₀))
  obtain ⟨E, B, hEB⟩ := (hs.const_mul 2).mono (hT₁ T₁ le_rfl).2.le
  have h0 := norm_pos_iff.mpr (hT₁ (T₁ + 1) (by linarith)).1.1
  refine ⟨‖coef (V (T₁ + 1)) j‖ * exp (-Ω (T₁ + 1) - 2 * B),
    ‖coef (V (T₁ + 1)) j‖ * exp (-Ω (T₁ + 1) + 2 * B), T₁ + 1, by positivity, by positivity,
    by linarith [(hT₁ T₁ le_rfl).2], fun T hT ↦ ?_⟩
  have hsub (t : ℝ) (ht : T₁ < t) : T₀ < t := (hT₁ t ht.le).2
  have key := exact_size (T₀ := T₁) (M := fun t ↦ coef (V t) j) (M' := fun t ↦ coef (V' t) j)
    (fun t ht ↦ h.hasDerivAt_coef (hsub t ht) j) (fun t ht ↦ hΩ t (hsub t ht))
    (fun t ht ↦ (hEB t ht).1) (fun t ht ↦ (hEB t ht).2) (fun t ht ↦ (hT₁ t ht.le).1.2)
    (lt_add_one T₁) hT
  constructor
  · refine le_of_eq_of_le ?_ key.1
    rw [mul_assoc, ← exp_add]; congr 2; ring
  · refine key.2.trans_eq ?_
    rw [mul_assoc, ← exp_add]; congr 2; ring

/-- **A small flow is won by a lower mode.** -/
theorem slower (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hκ₀ : 0 < κ₀)
    (hκ : ∀ T, T₀ < T → κ₀ ≤ κ T) (hE : ∀ T, T₀ < T → 0 < size V T)
    (hq : ∀ T, T₀ < T → |q₂ T| ≤ 2 * κ T) (h1 : Tendsto q₁ atTop (𝓝 0))
    (h2 : Tendsto q₂ atTop (𝓝 0)) (h3 : Tendsto ε atTop (𝓝 0)) {i : ℕ} {Ω : ℝ → ℝ}
    (hΩ : ∀ T, T₀ < T → HasDerivAt Ω (κ T * freq i ^ 2 + p₀ T) T)
    (hs : Summed (slack q₁ q₂ ε i) T₀)
    (small : Tendsto (fun T ↦ size V T * exp (-2 * Ω T)) atTop (𝓝 0)) :
    ∃ j, 1 ≤ j ∧ j < i ∧ Tendsto (fun T ↦ ‖coef (V T) j‖ ^ 2 / size V T) atTop (𝓝 1) := by
  -- a lower bound of the right size is impossible
  have absurd_of {c T₁ : ℝ} (hc : 0 < c) (hl : ∀ T, T₁ ≤ T → c ≤ size V T * exp (-2 * Ω T)) :
      False := by
    obtain ⟨T, hT, hT'⟩ := ((small.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop T₁)).exists
    exact absurd (hl T hT') (not_le.mpr hT)
  rcases h.one_mode hκ₀ hκ hE hq h1 h2 h3 i with ⟨j, hj, hji, hw⟩ | hw
  · rcases hji.lt_or_eq with hlt | rfl
    · exact ⟨j, hj, hlt, hw⟩
    obtain ⟨c, C, T₁, hc, -, hT₁, hb⟩ := h.winner_size hE hw hΩ hs
    refine (absurd_of (c := c ^ 2) (T₁ := T₁) (by positivity) fun T hT ↦ ?_).elim
    have b1 := pow_le_pow_left₀ (by positivity) (hb T hT).1 2
    have b2 := b1.trans (h.sq_coef_le (hT₁.trans_le hT) hj)
    calc c ^ 2 = (c * exp (Ω T)) ^ 2 * exp (-2 * Ω T) := by
          rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
          push_cast
          rw [show 2 * Ω T + -2 * Ω T = 0 by ring, exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right b2 (exp_pos _).le
  · obtain ⟨T₁, hT₁, hb⟩ := h.fast hκ hE hq h1 h2 h3 (g := 0) hw
      (mul_pos hκ₀ (sub_pos.mpr (freq_sq_lt i))) hΩ
    refine (absurd_of (c := size V T₁ * exp (-2 * Ω T₁)) (T₁ := T₁)
      (mul_pos (hE T₁ hT₁) (exp_pos _)) fun T hT ↦ ?_).elim
    calc _ = size V T₁ * exp (2 * (Ω T - Ω T₁) + 2 * 0 * (T - T₁)) * exp (-2 * Ω T) := by
          rw [mul_assoc (size V T₁), ← exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb T hT) (exp_pos _).le

end Flow

end MMSE.Two
