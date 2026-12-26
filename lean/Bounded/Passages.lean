import Bounded.Overlap

/-! A zero cannot escape, given the two estimates on its motion.

`q t` is the distance of the zero from the balance point and `v` is the sum of
the two conditional variances. The assumption `initial` is the estimate for the
first part of a passage, and `box` is the estimate on intervals comparable to
the distance. This file proves that they keep `q` bounded. -/

noncomputable section
open MeasureTheory Filter Real

namespace MMSE.Bounded

/-- Integral of the variance over the window of radius `H * D` about `T`. -/
def window (v : ℝ → ℝ) (H : ℕ) (D T : ℝ) : ℝ := ∫ t in (T - H * D)..(T + H * D), v t

/-- Weighted cost of the first part of a passage of scale `ρ` starting at `S`. -/
def startCost (v : ℝ → ℝ) (L ρ S : ℝ) : ℝ :=
  ∫ t, (if S ≤ t ∧ t ≤ S + L * ρ then (t - S) / ρ else 0) * v t

private theorem integral_mono_window {v : ℝ → ℝ} (hv : Integrable v) (hv0 : ∀ t, 0 ≤ v t)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ∫ t in c..d, v t ≤ ∫ t in a..b, v t :=
  intervalIntegral.integral_mono_interval hac hcd hdb
    (Eventually.of_forall hv0) hv.intervalIntegrable

/-- Consecutive windows centered at `T - i * D` count each time at most `2 * H` times. -/
theorem sum_window_le {v : ℝ → ℝ} (hv : Integrable v) (hv0 : ∀ t, 0 ≤ v t) {H m : ℕ}
    {D T a : ℝ} (hD : 0 < D) (ha : a ≤ T - (m + H) * D) :
    ∑ i ∈ Finset.range (m + 1), window v H D (T - i * D)
      ≤ 2 * H * ∫ t in a..(T + H * D), v t := by
  let g : ℕ → ℝ := fun i ↦ ∫ t in (0 : ℝ)..(T + H * D - i * D), v t
  have hg (i j : ℕ) : g i - g j = ∫ t in (T + H * D - j * D)..(T + H * D - i * D), v t :=
    intervalIntegral.integral_interval_sub_left hv.intervalIntegrable hv.intervalIntegrable
  have h1 (i : ℕ) : window v H D (T - i * D) = g i - g (i + 2 * H) := by
    rw [hg, window]
    congr 1 <;> push_cast <;> ring
  simp_rw [h1]
  rw [window_sum g (2 * H) (m + 1)]
  calc _ ≤ ∑ _l ∈ Finset.range (2 * H), ∫ t in a..(T + H * D), v t := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl' : (l : ℝ) + 1 ≤ 2 * H := by exact_mod_cast Finset.mem_range.mp hl
        rw [hg]
        refine integral_mono_window hv hv0 ?_ ?_ ?_
        · push_cast; nlinarith
        · push_cast
          have : (0 : ℝ) ≤ (m + 1) * D := by positivity
          linarith
        · have : (0 : ℝ) ≤ l * D := by positivity
          linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The estimate on boxes, repeated along consecutive intervals. -/
theorem long_motion {q v : ℝ → ℝ} (hv : Integrable v) (hv0 : ∀ t, 0 ≤ v t) {H : ℕ}
    {D S T x A c : ℝ} (hD : 0 < D) (hA : 0 ≤ A) (hx : S + (H + 3) * D ≤ x) (hxT : x ≤ T)
    (hsmall : ∫ t in S..(T + H * D), v t ≤ c)
    (box : ∀ T', x ≤ T' → T' ≤ T → window v H D T' ≤ c →
      ∀ s ∈ Set.Icc (T' - D) T', |q s - q T'| ≤ A * window v H D T') :
    |q x - q T| ≤ A * (2 * H * ∫ t in S..(T + H * D), v t) := by
  let m := ⌊(T - x) / D⌋₊
  have hm1 : (m : ℝ) * D ≤ T - x := by
    rw [← le_div_iff₀ hD]; exact Nat.floor_le (div_nonneg (by linarith) hD.le)
  have hm2 : T - x < (m + 1) * D := by
    rw [← div_lt_iff₀ hD]; exact Nat.lt_floor_add_one _
  have hH : (0 : ℝ) ≤ H * D := by positivity
  have hT (i : ℕ) (hi : i ≤ m) : x ≤ T - i * D ∧ T - i * D ≤ T := by
    have h1 : (i : ℝ) * D ≤ m * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hD.le
    have h2 : (0 : ℝ) ≤ i * D := by positivity
    constructor <;> linarith
  have hw (i : ℕ) (hi : i ≤ m) : window v H D (T - i * D) ≤ c := by
    obtain ⟨h1, h2⟩ := hT i hi
    refine (integral_mono_window hv hv0 ?_ ?_ ?_).trans hsmall <;> nlinarith
  have hstep (j : ℕ) (hj : j ≤ m) : |q (T - j * D) - q T|
      ≤ ∑ i ∈ Finset.range j, A * window v H D (T - i * D) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ m := by omega
      rw [Finset.sum_range_succ]
      have h1 := box _ (hT j hj').1 (hT j hj').2 (hw j hj') (T - (j + 1 : ℕ) * D)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      calc _ = |(q (T - j * D) - q T) + (q (T - (j + 1 : ℕ) * D) - q (T - j * D))| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ih hj') h1)
  have hlast := box _ (hT m le_rfl).1 (hT m le_rfl).2 (hw m le_rfl) x
    ⟨by linarith, (hT m le_rfl).1⟩
  calc |q x - q T| = |(q (T - m * D) - q T) + (q x - q (T - m * D))| := by congr 1; ring
    _ ≤ ∑ i ∈ Finset.range (m + 1), A * window v H D (T - i * D) := by
        rw [Finset.sum_range_succ]
        exact (abs_add_le _ _).trans (add_le_add (hstep m le_rfl) hlast)
    _ = A * ∑ i ∈ Finset.range (m + 1), window v H D (T - i * D) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_window_le hv hv0 hD (by nlinarith)) hA

/-- A continuous distance satisfying the two motion estimates stays bounded. -/
theorem bounded_of_passages {q v : ℝ → ℝ} (hq : Continuous q) (hv : Integrable v)
    (hv0 : ∀ t, 0 ≤ v t) {T₀ J L M : ℝ} {H : ℕ} (hM : 0 < M) (hL : 0 ≤ L)
    (hJ : (H + 3) * M ≤ J)
    (initial : ∃ ε > 0, ∃ ρ₀ T₁, ∀ ρ S s : ℝ, ρ₀ ≤ ρ → T₁ ≤ S → 0 ≤ s → s ≤ J * ρ →
      (1 / ρ + startCost v L ρ S) * (log ρ * log (log ρ)) < ε → q S ≤ ρ →
      (∀ t ∈ Set.Icc S (S + s), q t ≤ 2 * ρ) → q (S + s) ≤ 9 / 5 * ρ)
    (box : ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∃ ρ₀ T₁, ∀ ρ T : ℝ, ρ₀ ≤ ρ → T₁ ≤ T - (H + 3) * (M * ρ) →
      M * ρ * window v H (M * ρ) T * log ρ ≤ c * ρ →
      (∀ t ∈ Set.Icc (T - 3 * (M * ρ)) T, q t ≤ 2 * ρ) →
      ∀ s ∈ Set.Icc (T - M * ρ) T, |q s - q T| ≤ C * (M * ρ * window v H (M * ρ) T) * log ρ) :
    ∃ B, ∀ t, T₀ ≤ t → q t ≤ B := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε, hε, ρ₁, T₁, hinit⟩ := initial
  obtain ⟨C, c, hC, hc, ρ₂, T₂, hbox⟩ := box
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (q T₀) (one_lt_two (α := ℝ))
  have hτ (n : ℕ) := first_time hq (T₀ := T₀) (r := 2 ^ max n n₁)
    (hn₁.trans_le (pow_le_pow_right₀ one_le_two (le_max_right _ _)))
    (by obtain ⟨t, h1, h2⟩ := hcon (2 ^ max n n₁); exact ⟨t, h1, h2.le⟩)
  choose S hS0 hSq hSlt using hτ
  have hmono : Monotone S := by
    intro a b hab
    by_contra h
    have h1 := hSlt a (S b) (hS0 b) (not_le.mp h)
    rw [hSq b] at h1
    exact absurd (pow_le_pow_right₀ (one_le_two (α := ℝ)) (max_le_max_right n₁ hab))
      (not_le.mpr h1)
  -- the first times tend to infinity
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, ∀ n, n₂ ≤ n → max T₁ T₂ ≤ S n := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := T₀) (b := max T₁ T₂)).bddAbove_image hq.continuousOn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
    refine ⟨k, fun n hn ↦ ?_⟩
    by_contra h
    have h1 := hB ⟨S n, ⟨hS0 n, (not_le.mp h).le⟩, rfl⟩
    rw [hSq n] at h1
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ max n n₁ :=
      pow_le_pow_right₀ one_le_two (hn.trans (le_max_left _ _))
    linarith
  -- the total cost of a passage
  let E : ℝ := H * M
  let lw : ℕ → ℝ → ℝ := fun n t ↦ if S n + J * 2 ^ n ≤ S (n + 1) ∧ S n ≤ t ∧
      t ≤ S (n + 1) + E * 2 ^ n then (1 : ℝ) else 0
  have hE0 : 0 ≤ E := by positivity
  have hEJ : E < 2 * J := by
    have : (H : ℝ) * M + 3 * M ≤ J := by linarith
    simp only [E]; linarith
  have hlw0 (n : ℕ) (t : ℝ) : 0 ≤ lw n t := by simp only [lw]; split_ifs <;> norm_num
  let e : ℕ → ℝ := fun n ↦ (1 / 2 ^ n + startCost v L (2 ^ n) (S n)) + ∫ t, lw n t * v t
  have hst0 (n : ℕ) : 0 ≤ startCost v L (2 ^ n) (S n) := by
    refine integral_nonneg fun t ↦ mul_nonneg ?_ (hv0 t)
    split_ifs with h
    · exact div_nonneg (by linarith [h.1]) (by positivity)
    · exact le_rfl
  have hli0 (n : ℕ) : 0 ≤ ∫ t, lw n t * v t :=
    integral_nonneg fun t ↦ mul_nonneg (hlw0 n t) (hv0 t)
  have he0 (n : ℕ) : 0 ≤ e n := by
    have := hst0 n; have := hli0 n
    have : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
    simp only [e]; linarith
  have hes : Summable e := by
    refine (Summable.add ?_ (summable_passages hmono hL hv hv0)).add
      (summable_integral_of_weights (B := 1) (C := 2) hv hv0 hlw0 ?_ ?_ ?_)
    · simpa only [one_div_pow] using summable_geometric_two
    · intro n t; simp only [lw]; split_ifs <;> norm_num
    · intro n
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (MeasurableSet.const _).inter measurableSet_Icc
    · intro t N; exact long_overlap hmono hJ0.le hEJ t N
  -- choice of one light passage
  let δ : ℝ := min ε (min (c / M) (1 / (10 * (C * M * (2 * H) + 1))))
  have hK : 0 ≤ C * M * (2 * H) := by positivity
  have hδ : 0 < δ := lt_min hε (lt_min (by positivity) (by positivity))
  have hlarge : ∀ᶠ n : ℕ in atTop, max ρ₁ ρ₂ ≤ (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _
  obtain ⟨n, hn, hρ, hge⟩ := ((frequently_light he0 hes hδ).and_eventually
    (hlarge.and (eventually_ge_atTop (max 4 (max n₁ n₂))))).exists
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hge
  have hnn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hge
  have hnn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hge
  set ρ : ℝ := 2 ^ n with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hlog : exp 1 ≤ log ρ := by
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have := Real.log_two_gt_d9
    have := Real.exp_one_lt_d9
    rw [hρdef, Real.log_pow]; nlinarith
  have hlog0 : 0 < log ρ := (exp_pos 1).trans_le hlog
  have hll : 1 ≤ log (log ρ) := (le_log_iff_exp_le hlog0).mpr hlog
  have hel : e n * log ρ < δ := by
    refine lt_of_le_of_lt ?_ hn
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlog0.le hll) (he0 n)
  have q0 : q (S n) = ρ := by rw [hSq n, max_eq_left hnn₁]
  have q1 : q (S (n + 1)) = 2 * ρ := by
    rw [hSq (n + 1), max_eq_left (by omega), pow_succ, mul_comm]
  have hSS : S n ≤ S (n + 1) := hmono (Nat.le_succ n)
  have hup (t : ℝ) (h1 : S n ≤ t) (h2 : t ≤ S (n + 1)) : q t ≤ 2 * ρ := by
    rcases h2.eq_or_lt with h | h
    · rw [h, q1]
    · have := hSlt (n + 1) t ((hS0 n).trans h1) h
      rw [max_eq_left (by omega), pow_succ, mul_comm] at this
      exact this.le
  have hT₁ : T₁ ≤ S n := (le_max_left _ _).trans (hn₂ n hnn₂)
  have hT₂ : T₂ ≤ S n := (le_max_right _ _).trans (hn₂ n hnn₂)
  have hcost : (1 / ρ + startCost v L ρ (S n)) * (log ρ * log (log ρ)) < ε := by
    refine lt_of_le_of_lt ?_ (hn.trans_le (min_le_left _ _))
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlog0.le (by linarith))
    exact le_add_of_nonneg_right (hli0 n)
  have start (s : ℝ) (hs : 0 ≤ s) (hsJ : s ≤ J * ρ) (hsS : S n + s ≤ S (n + 1)) :
      q (S n + s) ≤ 9 / 5 * ρ :=
    hinit ρ (S n) s ((le_max_left _ _).trans hρ) hT₁ hs hsJ hcost q0.le
      fun t ht ↦ hup t ht.1 (ht.2.trans hsS)
  by_cases hlong : S n + J * ρ ≤ S (n + 1)
  · -- a long passage
    have hD : 0 < M * ρ := by positivity
    have hEρ : E * ρ = H * (M * ρ) := by simp only [E]; ring
    set I : ℝ := ∫ t in (S n)..(S (n + 1) + H * (M * ρ)), v t with hI
    have hIe : ∫ t, lw n t * v t = I := by
      have hle : S n ≤ S (n + 1) + H * (M * ρ) := by
        have : 0 ≤ (H : ℝ) * (M * ρ) := by positivity
        linarith
      rw [hI, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [lw, Set.indicator, Set.mem_Icc, ← hρdef, hEρ, hlong, true_and, ite_mul,
        one_mul, zero_mul]
    have hIel : I * log ρ < δ := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hlog0.le) hel
      have : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
      have := hst0 n
      simp only [e, hIe]; linarith
    have hx := start (J * ρ) (by positivity) le_rfl hlong
    have hJρ : (H + 3) * (M * ρ) ≤ J * ρ := by
      calc _ = ((H + 3) * M) * ρ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ hρ0.le
    have hmove := long_motion (q := q) (A := C * (M * ρ) * log ρ) (c := I) hv hv0 (H := H) hD
      (by positivity) (S := S n) (x := S n + J * ρ) (T := S (n + 1)) (by linarith) hlong le_rfl
      (fun T' h1 h2 h3 s hs ↦ by
        have h := hbox ρ T' ((le_max_right _ _).trans hρ) (by linarith) ?_ ?_ s hs
        · calc _ ≤ _ := h
            _ = _ := by ring
        · calc M * ρ * window v H (M * ρ) T' * log ρ ≤ M * ρ * I * log ρ := by gcongr
            _ = M * ρ * (I * log ρ) := by ring
            _ ≤ M * ρ * (c / M) := by
                refine mul_le_mul_of_nonneg_left ?_ hD.le
                exact hIel.le.trans ((min_le_right _ _).trans (min_le_left _ _))
            _ = c * ρ := by field_simp
        · intro t ht
          have : 0 ≤ (H : ℝ) * (M * ρ) := by positivity
          exact hup t (by linarith [ht.1]) (ht.2.trans h2))
    rw [q1] at hmove
    have hfin : C * (M * ρ) * log ρ * (2 * H * I) ≤ ρ / 10 := by
      calc _ = (C * M * (2 * H)) * (I * log ρ) * ρ := by ring
        _ ≤ (C * M * (2 * H)) * (1 / (10 * (C * M * (2 * H) + 1))) * ρ := by
            have := hIel.le.trans ((min_le_right _ _).trans (min_le_right _ _))
            gcongr
        _ ≤ 1 / 10 * ρ := by
            refine mul_le_mul_of_nonneg_right ?_ hρ0.le
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
        _ = _ := by ring
    have := (abs_le.mp (hmove.trans hfin)).1
    linarith
  · -- a short passage
    have h := start (S (n + 1) - S n) (by linarith) (by linarith [not_le.mp hlong]) (by linarith)
    rw [add_sub_cancel, q1] at h
    linarith

end MMSE.Bounded
