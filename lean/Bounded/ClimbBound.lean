import Bounded.Climb

/-! The climb estimate: at times at most a small multiple of the scale, the imaginary part
stays below `7 R / 10`. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate MeasureTheory

namespace MMSE.Bounded

theorem climb_numeric {C c₁ : ℝ} (hC : 1 ≤ C) (hc₁ : 0 < c₁) : ∃ c₀ C' R₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
    1 ≤ C' ∧ 64 ≤ R₀ ∧ ∀ R N t₁ : ℝ, R₀ ≤ R → 1 ≤ N → C' * (N * log R * log (log R)) ≤ R →
      c₁ * R / log R ≤ t₁ → t₁ ≤ c₀ * R → 1 ≤ log R ∧ C * N ≤ c₁ * R / log R ∧
      10 * C * (clock (N * log R) t₁ - clock (N * log R) (c₁ * R / log R)) ≤ 7 / 100 * R := by
  set c₀ := 1 / (250 * C) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨c₀, max (C / c₁) (1000 * C), max 64 (max (exp (exp 1)) (exp (c₀ / c₁))), hc₀0, ?_,
    by linarith [le_max_right (C / c₁) (1000 * C)], le_max_left _ _,
    fun R N t₁ hR hN hs ht ht' ↦ ?_⟩
  · rw [hc₀, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hR64 : 64 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have h1 : exp 1 ≤ log R := by
    rw [le_log_iff_exp_le hR0]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have h2 : c₀ / c₁ ≤ log R := by
    rw [le_log_iff_exp_le hR0]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hl1 : 1 ≤ log R := le_trans (by linarith [exp_one_gt_d9]) h1
  have hl0 : 0 < log R := by linarith
  have hll : 1 ≤ log (log R) := by rwa [le_log_iff_exp_le hl0]
  have hNl : 0 < N * log R := by positivity
  have hp : N * log R ≤ N * log R * log (log R) := le_mul_of_one_le_right hNl.le hll
  have hp0 : 0 ≤ N * log R * log (log R) := by positivity
  have hs1 := (mul_le_mul_of_nonneg_right (le_max_left (C / c₁) (1000 * C)) hp0).trans hs
  have hs2 := (mul_le_mul_of_nonneg_right (le_max_right (C / c₁) (1000 * C)) hp0).trans hs
  refine ⟨hl1, ?_, ?_⟩
  · rw [le_div_iff₀ hl0]
    have h3 := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C / c₁)).trans hs1
    calc _ = c₁ * (C / c₁ * (N * log R)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc₁.le
  · have hm : 0 < c₁ * R / log R := by positivity
    have ht0 : 0 < t₁ := hm.trans_le ht
    have h3 : log t₁ - log (c₁ * R / log R) ≤ 2 * log (log R) := by
      rw [← log_div ht0.ne' hm.ne', show 2 * log (log R) = log (log R ^ 2) by rw [log_pow]; norm_num]
      refine log_le_log (by positivity) ?_
      rw [div_le_iff₀ hm]
      calc t₁ ≤ c₀ * R := ht'
        _ ≤ c₁ * log R * R := by
          refine mul_le_mul_of_nonneg_right ?_ hR0.le
          rwa [div_le_iff₀ hc₁, mul_comm] at h2
        _ = _ := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h3 hNl.le
    have h5 : 10 * C * t₁ ≤ R / 25 := by
      calc _ ≤ 10 * C * (c₀ * R) := mul_le_mul_of_nonneg_left ht' (by positivity)
        _ = _ := by rw [hc₀]; field_simp; ring
    unfold clock
    have h6 : 10 * C * (N * log R * (log t₁ - log (c₁ * R / log R))) ≤ R / 50 := by
      calc _ ≤ 10 * C * (N * log R * (2 * log (log R))) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1000 * C * (N * log R * log (log R)) / 50 := by ring
        _ ≤ _ := by linarith
    have h7 : 0 ≤ 10 * C * (c₁ * R / log R) := by positivity
    linarith

/-- The set of good heights crossed by a function, measured with the clock. -/
theorem volume_crossed {Y : ℝ → ℝ} {t₁ tm R C Λ : ℝ} {b : Set ℝ} (ht₁ : 0 ≤ t₁)
    (hY : ContinuousOn Y (Icc 0 t₁)) (htm0 : 0 < tm) (htm1 : tm ≤ t₁) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hR : 0 < R) (hstart : ∀ s ∈ Icc 0 t₁, s ≤ tm → Y s ≤ 56 / 100 * R) (h0 : Y 0 ≤ 3 / 5 * R)
    (hend : 7 / 10 * R ≤ Y t₁)
    (hhit : ∀ t ∈ Icc 0 t₁, tm < t → 3 / 5 * R ≤ Y t → Y t ∉ b → ∃ ℓ, 0 < ℓ ∧ ℓ ≤ R / 50 ∧
      ∃ t' ∈ Icc 0 t, Y t - ℓ ≤ Y t' ∧ ℓ ≤ C * (1 + Λ / t) * (t - t')) :
    volume (Icc (3 / 5 * R) (7 / 10 * R) \ b)
      ≤ ENNReal.ofReal (10 * C * (clock Λ t₁ - clock Λ tm)) := by
  have hpos (y : ℝ) : 0 < max tm (firstTime Y t₁ y) := htm0.trans_le (le_max_left _ _)
  refine volume_le_of_growth (ℓ₀ := R / 50) (W := fun y ↦ clock Λ (max tm (firstTime Y t₁ y)))
    (fun a b hab ↦ clock_mono hΛ (hpos a) (max_le_max_left _ (monotone_firstTime ht₁ hab)))
    (fun y ↦ clock_mono hΛ htm0 (le_max_left _ _))
    (fun y ↦ clock_mono hΛ (hpos y) (max_le htm1 (firstTime_le ht₁ y))) hC fun y hy ↦ ?_
  obtain ⟨⟨hy1, hy2⟩, hyb⟩ := hy
  obtain ⟨htI, hYt⟩ := firstTime_attained ht₁ hY (h0.trans hy1) (hy2.trans hend)
  dsimp only
  generalize firstTime Y t₁ y = t at htI hYt
  have htmt : tm < t := by
    by_contra hc'
    have := hstart t htI (not_lt.mp hc')
    linarith
  obtain ⟨ℓ, hℓ0, hℓ, t', ht', hYt', hrate⟩ := hhit t htI htmt (by linarith) (by rwa [hYt])
  rw [hYt] at hYt'
  have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right htI.2
  have htmt' : tm ≤ t' := by
    by_contra hc'
    have := hstart t' (hsub ht') (not_le.mp hc').le
    linarith
  have h1 : clock Λ (max tm (firstTime Y t₁ (y - ℓ))) ≤ clock Λ t' := clock_mono hΛ (hpos _)
    (max_le htmt' (firstTime_le_of ht₁ (hsub ht') hYt'))
  refine ⟨ℓ, hℓ0, hℓ, hrate.trans ?_⟩
  rw [max_eq_right htmt.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((clock_growth hΛ (htm0.trans_le htmt') ht'.2).trans (by linarith)) hC

theorem interval_covered {b₁ b₂ : Set ℝ} {R v : ℝ} (hR : 0 < R) (hv0 : v ≤ 7 / 100 * R)
    (h₁ : volume b₁ ≤ ENNReal.ofReal (R / 100)) (h₂ : volume b₂ ≤ ENNReal.ofReal (R / 100))
    (h : volume (Icc (3 / 5 * R) (7 / 10 * R) \ (b₁ ∪ b₂)) ≤ ENNReal.ofReal v) : False := by
  have htotal : ENNReal.ofReal (R / 10) ≤ ENNReal.ofReal (R / 100 + R / 100 + 7 / 100 * R) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    calc _ = volume (Icc (3 / 5 * R) (7 / 10 * R)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ volume ((b₁ ∪ b₂) ∪ (Icc (3 / 5 * R) (7 / 10 * R) \ (b₁ ∪ b₂))) :=
          measure_mono fun y hy ↦ by
            by_cases hyb : y ∈ b₁ ∪ b₂
            · exact Or.inl hyb
            · exact Or.inr ⟨hy, hyb⟩
      _ ≤ (volume b₁ + volume b₂) + volume (Icc (3 / 5 * R) (7 / 10 * R) \ (b₁ ∪ b₂)) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add h₁ h₂) (h.trans (ENNReal.ofReal_le_ofReal hv0))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at htotal
  linarith

theorem norm_le_two {z : ℂ} {R : ℝ} (hR : 0 ≤ R) (h : |z.re| ≤ 11 / 10 * R ∧ |z.im| ≤ 11 / 10 * R) :
    ‖z‖ ≤ 2 * R := by
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 := sq_le_sq' (abs_le.mp h.1).1 (abs_le.mp h.1).2
  have h5 := sq_le_sq' (abs_le.mp h.2).1 (abs_le.mp h.2).2
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

variable {k₀ k₁ c κ : ℝ}

theorem climb {A J E : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hc : 0 < c) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (hE : 0 ≤ E) (hA : 40 * (k₁ + 3) ≤ A) : ∃ c₀ C R₀ : ℝ, 0 < c₀ ∧ 1 ≤ C ∧ 64 ≤ R₀ ∧
    ∀ (k R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (t₁ : ℝ), k₀ ≤ k → k ≤ k₁ →
      Half k c κ A J E R N g → Half k c κ A J E R N G → R₀ ≤ R → 1 ≤ N →
      C * (N * log R * log (log R)) ≤ R → 0 ≤ t₁ → t₁ ≤ c₀ * R → t₁ ≤ J * R →
      ContinuousOn Z (Icc 0 t₁) → (∀ s ∈ Icc (0 : ℝ) t₁, both k g G s (Z s) = 0) →
      (∀ s ∈ Icc 0 t₁, |(Z s).re| ≤ 11 / 10 * R ∧ |(Z s).im| ≤ 11 / 10 * R) →
      (Z 0).im ≤ 11 / 20 * R → (Z t₁).im ≤ 7 / 10 * R := by
  set D := 504000 * A * (k₁ + 3) + 168 * (k₁ + 3) ^ 2 + 1 with hD
  have hA0 : 0 < A := by linarith
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 504000 * A * (k₁ + 3) + 168 * (k₁ + 3) ^ 2 := by positivity
    linarith
  obtain ⟨C₁, hC₁, hhit⟩ := hit_time (D := D) hk₀ hk₁ hc hκ hD1
  obtain ⟨c₁, R₁, hc₁, hR₁, hslow⟩ := slow_start (η := 1 / 100) hE hk₁ (by norm_num)
  obtain ⟨c₀, C', R₀, hc₀, hc₀1, hC', hR₀, hnum⟩ := climb_numeric hC₁ hc₁
  refine ⟨c₀, C', max R₀ (max R₁ (exp (exp 1))), hc₀, hC', hR₀.trans (le_max_left _ _),
    fun k R N g G Z t₁ hk hk' h h' hR hN hs ht₁ htc htJ hZ hZ0 hb h0 ↦ ?_⟩
  have hR' : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRe : exp (exp 1) ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR64 : 64 ≤ R := hR₀.trans hR'
  have hR0 : 0 < R := by linarith
  have hk0 : 0 < k := hk₀.trans_le hk
  by_contra hcon
  push_neg at hcon
  set tm := c₁ * R / log R with htm
  have hl1 : exp 1 ≤ log R := by rwa [le_log_iff_exp_le hR0]
  have hl0 : 0 < log R := (exp_pos 1).trans_le hl1
  have hll : 1 ≤ log (log R) := by rwa [le_log_iff_exp_le hl0]
  have hNR : N ≤ R := by
    have e1 : 1 ≤ log R := le_trans (by linarith [exp_one_gt_d9]) hl1
    have e2 : N ≤ N * log R := le_mul_of_one_le_right (by linarith) e1
    have e3 : N * log R ≤ N * log R * log (log R) :=
      le_mul_of_one_le_right (by nlinarith) hll
    have e4 : N * log R * log (log R) ≤ C' * (N * log R * log (log R)) :=
      le_mul_of_one_le_left (by linarith) hC'
    linarith
  -- the slow start
  have hstart (s : ℝ) (hs : s ∈ Icc 0 t₁) (hsm : s ≤ tm) : (Z s).im ≤ 56 / 100 * R := by
    have hsub : Icc 0 s ⊆ Icc 0 t₁ := Icc_subset_Icc_right hs.2
    have h1 := hslow k c κ A J R N g G Z s hk0 hk' h h' hR1 hNR hs.1 hsm (hs.2.trans htJ)
      (hZ.mono hsub) (fun t ht ↦ norm_le_two hR0.le (hb t (hsub ht))) (fun t ht ↦ hZ0 t (hsub ht))
    have h2 := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans h1)
    rw [Complex.sub_im] at h2
    linarith
  have htm1 : tm < t₁ := by
    by_contra hc'
    have := hstart t₁ (right_mem_Icc.mpr ht₁) (not_lt.mp hc')
    linarith
  obtain ⟨hl, hCN, hclock⟩ := hnum R N t₁ hR' hN hs htm1.le htc
  have htm0 : 0 < tm := by positivity
  have hΛ0 : 0 ≤ N * log R := by positivity
  have hDle : 504000 * A * (k₁ + 3) + 168 * (k₁ + 3) ^ 2 ≤ D := by linarith
  refine interval_covered hR0 hclock (h.volume_bad hk₁ hJ hR0 hN hA hDle)
    (h'.volume_bad hk₁ hJ hR0 hN hA hDle) (volume_crossed (Y := fun s ↦ (Z s).im) ht₁
      (Complex.continuous_im.comp_continuousOn hZ) htm0 htm1.le hΛ0 (by linarith) hR0 hstart
      (by linarith) hcon.le fun t htI htmt hy hyb ↦ ?_)
  rw [mem_union, not_or] at hyb
  have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right htI.2
  have hre : t + |(Z t).re| ≤ 2 * R := by
    have e1 := (hb t htI).1
    have e2 : t ≤ c₀ * R := htI.2.trans htc
    have e3 : c₀ * R ≤ 1 / 2 * R := mul_le_mul_of_nonneg_right hc₀1 hR0.le
    linarith
  exact hhit k A J E R N g G Z t hk hk' hA h h' hR64 hN (htm0.trans htmt) (htI.2.trans htJ) hre
    ((hb t htI).2.trans (by linarith)) (hZ.mono hsub) (fun s hs ↦ hZ0 s (hsub hs))
    (hCN.trans htmt.le) hyb.1 hyb.2 (by linarith)

end MMSE.Bounded
