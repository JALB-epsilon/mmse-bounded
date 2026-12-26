import Two.Flow

/-! One mode wins: the share of the energy above each mode tends to zero or to one. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

/-- The energy of the first `j` components. -/
def low (V : ℝ → ℝ → ℂ) (j : ℕ) (T : ℝ) : ℝ := ∑ k ∈ Finset.range j, ‖coef (V T) (k + 1)‖ ^ 2

/-- The share of the energy above the first `j` components. -/
def share (V : ℝ → ℝ → ℂ) (j : ℕ) (T : ℝ) : ℝ := 1 - low V j T / size V T

/-- The error in the growth of the share. -/
def loss (q₁ q₂ ε : ℝ → ℝ) (j : ℕ) (T : ℝ) : ℝ :=
  |q₂ T| * freq (j + 1) ^ 2 + (2 * ε T + |q₁ T| + |q₂ T|) + 4 * j * slack q₁ q₂ ε j T

theorem freq_mono {j k : ℕ} (h : j ≤ k) : freq j ≤ freq k := by
  unfold freq
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  gcongr

theorem freq_sq_lt (j : ℕ) : freq j ^ 2 < freq (j + 1) ^ 2 := by
  refine pow_lt_pow_left₀ ?_ (freq_nonneg j) two_ne_zero
  unfold freq
  push_cast
  nlinarith [pi_pos]

theorem slack_mono {q₁ q₂ ε : ℝ → ℝ} {T : ℝ} {j k : ℕ} (h : j ≤ k) :
    slack q₁ q₂ ε j T ≤ slack q₁ q₂ ε k T := by
  unfold slack
  have := freq_mono h
  gcongr

theorem tendsto_slack {q₁ q₂ ε : ℝ → ℝ} (h1 : Tendsto q₁ atTop (𝓝 0)) (h2 : Tendsto q₂ atTop (𝓝 0))
    (h3 : Tendsto ε atTop (𝓝 0)) (j : ℕ) : Tendsto (slack q₁ q₂ ε j) atTop (𝓝 0) := by
  have := h3.add ((h1.abs.add h2.abs).const_mul (freq j + 1))
  simpa [slack] using this

theorem tendsto_loss {q₁ q₂ ε : ℝ → ℝ} (h1 : Tendsto q₁ atTop (𝓝 0)) (h2 : Tendsto q₂ atTop (𝓝 0))
    (h3 : Tendsto ε atTop (𝓝 0)) (j : ℕ) : Tendsto (loss q₁ q₂ ε j) atTop (𝓝 0) := by
  have := ((h2.abs.mul_const (freq (j + 1) ^ 2)).add (((h3.const_mul 2).add h1.abs).add h2.abs)).add
    ((tendsto_slack h1 h2 h3 j).const_mul (4 * (j : ℝ)))
  simpa [loss] using this

namespace Flow

variable {V V' Vx Vxx p : ℝ → ℝ → ℂ} {κ p₀ q₁ q₂ ε : ℝ → ℝ} {T₀ T : ℝ}

theorem low_nonneg (V : ℝ → ℝ → ℂ) (j : ℕ) (T : ℝ) : 0 ≤ low V j T :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem low_le (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (j : ℕ) :
    low V j T ≤ size V T :=
  sum_le_hasSum (Finset.range j) (fun _ _ ↦ by positivity) (parseval (h.cont_V hT))

theorem eps_nonneg (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) : 0 ≤ ε T :=
  (norm_nonneg _).trans (h.small T hT 0 ⟨by norm_num, by norm_num⟩)

theorem slack_nonneg (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (j : ℕ) :
    0 ≤ slack q₁ q₂ ε j T := by
  have h1 := h.eps_nonneg hT
  have h2 := freq_nonneg j
  unfold slack
  positivity

/-- The growth of the low components. -/
theorem low_growth (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (j : ℕ) :
    ∃ y, HasDerivAt (low V j) y T ∧
      y ≤ 2 * κ T * ∑ k ∈ Finset.range j, freq (k + 1) ^ 2 * ‖coef (V T) (k + 1)‖ ^ 2 +
        2 * p₀ T * low V j T + 4 * j * slack q₁ q₂ ε j T * size V T := by
  choose r hr hr' using fun k : ℕ ↦ hasDerivAt_sq (M := fun t ↦ coef (V t) (k + 1))
    (M' := fun t ↦ coef (V' t) (k + 1)) (h.hasDerivAt_coef hT (k + 1))
    (κ T * freq (k + 1) ^ 2 + p₀ T)
  refine ⟨_, HasDerivAt.fun_sum fun k _ ↦ hr k, ?_⟩
  set m := ∫ x in (-1 : ℝ)..1, ‖V T x‖ with hm
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _
  have hm2 : m ^ 2 ≤ 2 * size V T := sq_int_le (h.cont_V hT)
  have h1 : ∀ k ∈ Finset.range j,
      2 * ((κ T * freq (k + 1) ^ 2 + p₀ T) * ‖coef (V T) (k + 1)‖ ^ 2) + 2 * r k ≤
      2 * κ T * (freq (k + 1) ^ 2 * ‖coef (V T) (k + 1)‖ ^ 2) +
        2 * p₀ T * ‖coef (V T) (k + 1)‖ ^ 2 + 4 * slack q₁ q₂ ε j T * size V T := fun k hk ↦ by
    have b1 := (le_abs_self _).trans (hr' k)
    have b2 := h.coef_near hT (k + 1)
    have b3 := norm_coef_le (h.cont_V hT) (k + 1)
    have b4 : slack q₁ q₂ ε (k + 1) T ≤ slack q₁ q₂ ε j T :=
      slack_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have b5 := mul_le_mul b3 (b2.trans (mul_le_mul_of_nonneg_right b4 hm0)) (norm_nonneg _) hm0
    have b6 := mul_le_mul_of_nonneg_left hm2 (h.slack_nonneg hT j)
    have b7 : m * (slack q₁ q₂ ε j T * m) = slack q₁ q₂ ε j T * m ^ 2 := by ring
    rw [← hm, b7] at b5
    linarith
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, low]
  ring

/-- The gap inequality along the flow. -/
theorem gap_flow (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (j : ℕ) :
    ∑ k ∈ Finset.range j, freq (k + 1) ^ 2 * ‖coef (V T) (k + 1)‖ ^ 2 +
      freq (j + 1) ^ 2 * (size V T - low V j T) ≤ ∫ x in (-1 : ℝ)..1, ‖Vx T x‖ ^ 2 :=
  gap (h.space T hT) (h.cont_Vx hT) (h.right T hT) (h.left T hT) j

/-- **The growth of the share.** -/
theorem share_growth (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (j : ℕ)
    (hE : 0 < size V T) (hq : |q₂ T| ≤ 2 * κ T) :
    ∃ s', HasDerivAt (share V j) s' T ∧
      2 * κ T * (freq (j + 1) ^ 2 - freq j ^ 2) * (share V j T * (1 - share V j T)) -
        loss q₁ q₂ ε j T ≤ s' := by
  obtain ⟨e, he, he'⟩ := h.size_growth hT
  obtain ⟨y, hy, hy'⟩ := h.low_growth hT j
  refine ⟨_, (hy.div he hE.ne').const_sub 1, ?_⟩
  have g1 := h.gap_flow hT j
  set Λ := ∑ k ∈ Finset.range j, freq (k + 1) ^ 2 * ‖coef (V T) (k + 1)‖ ^ 2 with hΛ
  set N := size V T with hN
  set Y := low V j T with hY
  set D := ∫ x in (-1 : ℝ)..1, ‖Vx T x‖ ^ 2
  set l := freq (j + 1) ^ 2 with hl
  set l₀ := freq j ^ 2 with hl₀
  set η := 2 * ε T + |q₁ T| + |q₂ T| with hη
  set σ := slack q₁ q₂ ε j T with hσ
  have hY0 : 0 ≤ Y := low_nonneg V j T
  have hYN : Y ≤ N := h.low_le hT j
  have hη0 : 0 ≤ η := by have := h.eps_nonneg hT; positivity
  have hll : l₀ ≤ l := (freq_sq_lt j).le
  have hl0 : 0 ≤ l := by positivity
  have hκ : 0 ≤ 2 * κ T := (abs_nonneg _).trans hq
  have hΛY : Λ ≤ l₀ * Y := by
    rw [hΛ, hY, low, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 := freq_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have h2 : freq (k + 1) ^ 2 ≤ l₀ := pow_le_pow_left₀ (freq_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have a1 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.mpr hq)
  have a2 : Λ + l * (N - Y) ≤ l * N := by nlinarith
  have a3 := mul_le_mul_of_nonneg_left a2 (abs_nonneg (q₂ T))
  have a4 : 2 * κ T * (Λ + l * (N - Y)) - |q₂ T| * (l * N) + (2 * p₀ T - η) * N ≤ e := by linarith
  have a5 := mul_le_mul_of_nonneg_left a4 hY0
  have a6 := mul_le_mul_of_nonneg_right hy' hE.le
  have a7 : Y * ((|q₂ T| * l + η) * N) ≤ N * ((|q₂ T| * l + η) * N) :=
    mul_le_mul_of_nonneg_right hYN (by positivity)
  have a8 : 2 * κ T * (N - Y) * Λ ≤ 2 * κ T * (N - Y) * (l₀ * Y) :=
    mul_le_mul_of_nonneg_left hΛY (mul_nonneg hκ (sub_nonneg.mpr hYN))
  have core : 2 * κ T * (l - l₀) * ((N - Y) * Y) - loss q₁ q₂ ε j T * N ^ 2 ≤ Y * e - y * N := by
    rw [loss, ← hl, ← hη, ← hσ]
    linarith
  have e1 : 2 * κ T * (l - l₀) * (share V j T * (1 - share V j T)) - loss q₁ q₂ ε j T =
      (2 * κ T * (l - l₀) * ((N - Y) * Y) - loss q₁ q₂ ε j T * N ^ 2) / N ^ 2 := by
    rw [share, ← hN, ← hY]
    field_simp
    ring
  have e2 : -((y * N - Y * e) / N ^ 2) = (Y * e - y * N) / N ^ 2 := by ring
  rw [e1]
  exact (div_le_div_of_nonneg_right core (by positivity)).trans_eq e2.symm

variable {κ₀ : ℝ}

theorem share_mem (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hT : T₀ < T) (j : ℕ)
    (hE : 0 < size V T) : 0 ≤ share V j T ∧ share V j T ≤ 1 := by
  have h1 := div_le_one_of_le₀ (h.low_le hT j) hE.le
  have h2 := div_nonneg (low_nonneg V j T) hE.le
  constructor <;> rw [share] <;> linarith

/-- **Zero or one** for each share. -/
theorem share_zero_or_one (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hκ₀ : 0 < κ₀)
    (hκ : ∀ T, T₀ < T → κ₀ ≤ κ T) (hE : ∀ T, T₀ < T → 0 < size V T)
    (hq : ∀ T, T₀ < T → |q₂ T| ≤ 2 * κ T) (h1 : Tendsto q₁ atTop (𝓝 0))
    (h2 : Tendsto q₂ atTop (𝓝 0)) (h3 : Tendsto ε atTop (𝓝 0)) (j : ℕ) :
    Tendsto (share V j) atTop (𝓝 0) ∨ Tendsto (share V j) atTop (𝓝 1) := by
  choose! s' hs' using fun T (hT : T₀ < T) ↦ h.share_growth hT j (hE T hT) (hq T hT)
  have hd := sub_pos.mpr (freq_sq_lt j)
  refine zero_or_one (g := 2 * κ₀ * (freq (j + 1) ^ 2 - freq j ^ 2)) (by positivity)
    (fun T hT ↦ (hs' T hT).1) (fun T hT ↦ h.share_mem hT j (hE T hT)) (tendsto_loss h1 h2 h3 j)
    fun T hT ↦ ?_
  have h4 := h.share_mem hT j (hE T hT)
  have h5 : 0 ≤ share V j T * (1 - share V j T) := mul_nonneg h4.1 (by linarith [h4.2])
  have h6 := hκ T hT
  refine le_trans ?_ (hs' T hT).2
  gcongr

/-- **One mode wins**, or the energy leaves the first `i` modes. -/
theorem one_mode (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) (hκ₀ : 0 < κ₀)
    (hκ : ∀ T, T₀ < T → κ₀ ≤ κ T) (hE : ∀ T, T₀ < T → 0 < size V T)
    (hq : ∀ T, T₀ < T → |q₂ T| ≤ 2 * κ T) (h1 : Tendsto q₁ atTop (𝓝 0))
    (h2 : Tendsto q₂ atTop (𝓝 0)) (h3 : Tendsto ε atTop (𝓝 0)) (i : ℕ) :
    (∃ j, 1 ≤ j ∧ j ≤ i ∧ Tendsto (fun T ↦ ‖coef (V T) j‖ ^ 2 / size V T) atTop (𝓝 1)) ∨
      Tendsto (share V i) atTop (𝓝 1) := by
  induction i with
  | zero =>
    right
    have : share V 0 = fun _ ↦ (1 : ℝ) := funext fun T ↦ by simp [share, low]
    rw [this]
    exact tendsto_const_nhds
  | succ i ih =>
    rcases ih with ⟨j, hj, hji, h4⟩ | h4
    · exact Or.inl ⟨j, hj, hji.trans (Nat.le_succ i), h4⟩
    rcases h.share_zero_or_one hκ₀ hκ hE hq h1 h2 h3 (i + 1) with h5 | h5
    · refine Or.inl ⟨i + 1, by omega, le_rfl, ?_⟩
      have h6 := h4.sub h5
      rw [sub_zero] at h6
      refine h6.congr fun T ↦ ?_
      rw [share, share, low, low, Finset.sum_range_succ]
      ring
    · exact Or.inr h5

/-- The winning mode has an almost exact equation. -/
theorem winner_near (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀) {j : ℕ}
    (hE : ∀ T, T₀ < T → 0 < size V T)
    (hj : Tendsto (fun T ↦ ‖coef (V T) j‖ ^ 2 / size V T) atTop (𝓝 1)) :
    ∀ᶠ T in atTop, coef (V T) j ≠ 0 ∧
      ‖coef (V' T) j - ((κ T * freq j ^ 2 + p₀ T : ℝ) : ℂ) * coef (V T) j‖ ≤
        2 * slack q₁ q₂ ε j T * ‖coef (V T) j‖ := by
  filter_upwards [hj.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_gt_atTop T₀] with T h1 hT
  have h2 := hE T hT
  rw [lt_div_iff₀ h2] at h1
  refine ⟨fun h3 ↦ ?_, (h.coef_near hT j).trans ?_⟩
  · rw [h3, norm_zero] at h1
    linarith
  have h3 := sq_int_le (h.cont_V hT)
  have h4 : (∫ x in (-1 : ℝ)..1, ‖V T x‖) ≤ 2 * ‖coef (V T) j‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h5 : ∫ x in (-1 : ℝ)..1, ‖V T x‖ ^ 2 = size V T := rfl
    rw [h5] at h3
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (h.slack_nonneg hT j)
  linarith

/-- If the energy leaves the first `i` modes, it grows at least like the mode `i`. -/
theorem fast (h : Flow V V' Vx Vxx p κ p₀ q₁ q₂ ε T₀)
    (hκ : ∀ T, T₀ < T → κ₀ ≤ κ T) (hE : ∀ T, T₀ < T → 0 < size V T)
    (hq : ∀ T, T₀ < T → |q₂ T| ≤ 2 * κ T) (h1 : Tendsto q₁ atTop (𝓝 0))
    (h2 : Tendsto q₂ atTop (𝓝 0)) (h3 : Tendsto ε atTop (𝓝 0)) {i : ℕ}
    (hs : Tendsto (share V i) atTop (𝓝 1)) {Ω : ℝ → ℝ} {g : ℝ}
    (hg : g < κ₀ * (freq (i + 1) ^ 2 - freq i ^ 2))
    (hΩ : ∀ T, T₀ < T → HasDerivAt Ω (κ T * freq i ^ 2 + p₀ T) T) :
    ∃ T₁, T₀ < T₁ ∧ ∀ T, T₁ ≤ T →
      size V T₁ * exp (2 * (Ω T - Ω T₁) + 2 * g * (T - T₁)) ≤ size V T := by
  set l := freq (i + 1) ^ 2 with hl
  set l₀ := freq i ^ 2 with hl₀
  have hl0 : 0 ≤ l := by positivity
  have lim : Tendsto (fun T ↦ 2 * κ₀ * (l * share V i T - l₀) - |q₂ T| * l -
      (2 * ε T + |q₁ T| + |q₂ T|)) atTop (𝓝 (2 * κ₀ * (l * 1 - l₀) - |0| * l -
      (2 * 0 + |0| + |0|))) :=
    (((((hs.const_mul l).sub_const l₀).const_mul (2 * κ₀)).sub (h2.abs.mul_const l)).sub
      (((h3.const_mul 2).add h1.abs).add h2.abs))
  have lim2 : Tendsto (fun T ↦ l * share V i T - l₀) atTop (𝓝 (l * 1 - l₀)) :=
    (hs.const_mul l).sub_const l₀
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((lim.eventually (lt_mem_nhds (show 2 * g < _ by
    simp only [abs_zero, zero_mul, mul_zero, sub_zero, add_zero, mul_one]
    linarith))).and ((lim2.eventually (lt_mem_nhds (show 0 < l * 1 - l₀ by
      rw [mul_one]; exact sub_pos.mpr (freq_sq_lt i)))).and (eventually_gt_atTop T₀)))
  have hT₀ (T : ℝ) (hT : T₁ ≤ T) : T₀ < T := (hT₁ T hT).2.2
  refine ⟨T₁, hT₀ T₁ le_rfl, fun T hT ↦ ?_⟩
  have key : ∀ t, T₁ ≤ t → ∃ d, HasDerivAt
      (fun t ↦ size V t * exp (-2 * Ω t - 2 * g * t)) d t ∧ 0 ≤ d := fun t ht ↦ by
    obtain ⟨c1, c2, ht0⟩ := hT₁ t ht
    obtain ⟨e, he, he'⟩ := h.size_growth ht0
    have h4 := (((hΩ t ht0).const_mul (-2)).sub ((hasDerivAt_id t).const_mul (2 * g))).exp
    refine ⟨_, he.mul h4, ?_⟩
    have hN := hE t ht0
    have hsm := h.share_mem ht0 i hN
    have g1 := h.gap_flow ht0 i
    have g2 : 0 ≤ ∑ k ∈ Finset.range i, freq (k + 1) ^ 2 * ‖coef (V t) (k + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have g3 : size V t - low V i t = share V i t * size V t := by
      rw [share]; field_simp
    have g4 : l * share V i t * size V t ≤ ∫ x in (-1 : ℝ)..1, ‖Vx t x‖ ^ 2 := by
      rw [g3] at g1; linarith
    have g5 := mul_le_mul_of_nonneg_left g4 (sub_nonneg.mpr (hq t ht0))
    have g6 : 2 * κ₀ * (l * share V i t - l₀) ≤ 2 * κ t * (l * share V i t - l₀) := by
      have := hκ t ht0
      gcongr
    have g7 : |q₂ t| * (l * share V i t) ≤ |q₂ t| * l :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hl0 hsm.2) (abs_nonneg _)
    have g8 : 2 * (κ t * l₀ + p₀ t) + 2 * g ≤ (2 * κ t - |q₂ t|) * (l * share V i t) +
        (2 * p₀ t - (2 * ε t + |q₁ t| + |q₂ t|)) := by linarith
    have g9 := mul_le_mul_of_nonneg_right g8 hN.le
    have g10 : (2 * (κ t * l₀ + p₀ t) + 2 * g) * size V t ≤ e := by linarith
    have g11 := mul_le_mul_of_nonneg_right g10 (exp_pos (-2 * Ω t - 2 * g * t)).le
    refine le_of_le_of_eq (sub_nonneg.mpr g11) ?_
    simp only [Pi.sub_apply, id_eq]
    ring
  have h5 : size V T₁ * exp (-2 * Ω T₁ - 2 * g * T₁) ≤ size V T * exp (-2 * Ω T - 2 * g * T) := by
    refine (monotoneOn_of_deriv_nonneg (convex_Icc T₁ T)
      (f := fun t ↦ size V t * exp (-2 * Ω t - 2 * g * t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    · obtain ⟨d, h2, -⟩ := key t ht.1
      exact h2.continuousAt.continuousWithinAt
    · obtain ⟨d, h2, -⟩ := key t (interior_subset ht).1
      exact h2.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h2, h3⟩ := key t (interior_subset ht).1
      rw [h2.deriv]; exact h3
  calc _ = size V T₁ * exp (-2 * Ω T₁ - 2 * g * T₁) * exp (2 * Ω T + 2 * g * T) := by
        rw [mul_assoc (size V T₁), ← exp_add]; congr 2; ring
    _ ≤ size V T * exp (-2 * Ω T - 2 * g * T) * exp (2 * Ω T + 2 * g * T) := by gcongr
    _ = size V T := by
        rw [mul_assoc (size V T), ← exp_add, show -2 * Ω T - 2 * g * T + (2 * Ω T + 2 * g * T) = 0 by ring,
          exp_zero, mul_one]

end Flow

end MMSE.Two
