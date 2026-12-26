import Bounded.SlowStart

/-! Motion of a zero during a passage, at times comparable to the scale, and to the side. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

theorem scale_ok {C K δ R N : ℝ} (hC : 0 < C) (hK : 0 < K) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hR : 4 ≤ R) (hN : 0 ≤ N) (h : C * K / δ * (N * log R) ≤ R) :
    C * (K * N * log (2 + δ * R)) ≤ δ * R := by
  have h1 : log (2 + δ * R) ≤ log R := log_le_log (by positivity) (by nlinarith)
  calc _ ≤ C * (K * N * log R) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hC.le
    _ = δ * (C * K / δ * (N * log R)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hδ.le

variable {k₀ k₁ c κ : ℝ}

/-- One step on the side of the first half. -/
theorem solo_step {δ η : ℝ} (hk₁ : 0 < k₁) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 64) (hη : 0 < η)
    (hη1 : η < 1) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k c κ A J E R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (s s' : ℝ), 0 < k → k ≤ k₁ → 0 ≤ c →
      0 ≤ κ → 2 ≤ A → Half k c κ A J E R N g → Half k c κ A J E R N G → 1 / δ ≤ R → 1 ≤ N →
      C * (N * log R) ≤ R → 0 ≤ s → s ≤ s' → s' ≤ J * R → s' - s ≤ δ * R / (1 + k₁) →
      ContinuousOn Z (Icc s s') → (∀ t ∈ Icc s s', both k g G t (Z t) = 0) →
      32 * (δ * R) ≤ (Z s).re → (Z s).re ≤ 11 / 10 * R → |(Z s).im| ≤ 11 / 10 * R →
      ‖Z s' + k * (s' - s) - Z s‖ ≤ η * (δ * R) := by
  obtain ⟨C, hC, hstep⟩ := exists_step_single hη hη1
  set n := ⌈11 / (30 * δ)⌉₊ with hn
  have hn' : 11 / 10 ≤ 3 * δ * n := by
    have := Nat.le_ceil (11 / (30 * δ))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  set K : ℝ := 245 ^ n * 2 with hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 245 ^ n := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨max 1 (C * K / δ), le_max_left _ _, fun k c κ A J E R N g G Z s s' hk hk' hc hκ hA h h' hR
    hN hs hs0 hss hsJ hℓ hZ hZ0 hre hre' him ↦ ?_⟩
  have hR64 : 64 ≤ R := le_trans (by rw [le_div_iff₀ hδ]; linarith) hR
  have hR0 : 0 < R := by linarith
  have hr : 0 < δ * R := by positivity
  have hr1 : 1 ≤ δ * R := by rwa [div_le_iff₀ hδ, mul_comm] at hR
  have hlog : 0 ≤ N * log R := mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hs' : C * K / δ * (N * log R) ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog).trans hs
  have hok := scale_ok (by linarith) (by linarith) hδ (by linarith) (by linarith)
    (by linarith) hs'
  have hτ0 : 0 ≤ s' - s := sub_nonneg.mpr hss
  rw [le_div_iff₀ (by positivity)] at hℓ
  have hkn : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk.le]
  refine hstep (solo k g G) k 0 (δ * R) s s' (K * N) Z (by nlinarith) hok hr1 hss (by nlinarith)
    (by rw [hkn]; nlinarith) (h.heat_solo h') (fun t ht ↦ ⟨0, ?_⟩) hZ
    (fun t ht ↦ solo_eq_zero (hZ0 t ht))
  have htJ : t ∈ Icc 0 (J * R) := ⟨hs0.trans ht.1, ht.2.trans hsJ⟩
  have hup : (Z s).re + 32 * (δ * R) ≤ A * R := by nlinarith
  have h1 := h.sized_solo h' hc hκ htJ hr (N' := 2 * N) (by linarith) (by linarith) (w := Z s)
    (q := ((Z s).re : ℂ)) n hre hup (by simpa using hre) (by simpa using hup)
    ((exp_le_exp.mpr (by linarith)).trans (h.le_solo h' htJ (Z s).re)) (by
      have e : Z s - ((Z s).re : ℂ) = (Z s).im * Complex.I := by apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      nlinarith)
  rwa [hK, mul_assoc]

theorem Half.sized_common {k c κ A J E R N : ℝ} {g G : ℂ → ℂ → ℂ} (h : Half k c κ A J E R N g)
    (h' : Half k c κ A J E R N G) {t r : ℝ} (ht : t ∈ Icc 0 (J * R)) (hr : 0 < r) (hN : 0 < N)
    {w : ℂ} (n : ℕ) (hw : |w.re| ≤ c * t - 32 * r) (hw' : |w.re| + 32 * r ≤ A * R)
    (hn : |w.im| ≤ 3 * r * n) :
    Sized (g t) w r 0 (245 ^ n * N) ∧ Sized (refl G t) w r 0 (245 ^ n * N) := by
  have a1 := le_abs_self w.re
  have a2 := neg_abs_le w.re
  have hle (x : ℂ) : x.re ≤ ‖x‖ := (le_abs_self _).trans (Complex.abs_re_le_norm x)
  have e1 : ‖w - (w.re : ℂ)‖ ≤ 3 * r * n := by
    have e : w - (w.re : ℂ) = w.im * Complex.I := by apply Complex.ext <;> simp
    rwa [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have e2 : ‖-conj w - ((-w.re : ℝ) : ℂ)‖ ≤ 3 * r * n := by
    have e : -conj w - ((-w.re : ℝ) : ℂ) = w.im * Complex.I := by apply Complex.ext <;> simp
    rwa [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact h.sized_both h' ht hr le_rfl hN n hw hw' (by rw [Complex.ofReal_re]; linarith)
    (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)
    (by rw [Complex.ofReal_re]; linarith) ((h.low t ht _).trans (hle _))
    ((h'.low t ht _).trans (hle _)) e1 e2

/-- One step in the common region. -/
theorem pair_step {c₀ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hc : 0 < c) (hc₀ : 0 < c₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ η : ℝ, 0 < δ → δ ≤ 1 / 64 → 64 * δ ≤ c * c₀ → 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k κ A J E R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (s s' : ℝ), k₀ ≤ k → k ≤ k₁ → 2 ≤ A →
      Half k c κ A J E R N g → Half k c κ A J E R N G → 1 / δ ≤ R → 1 ≤ N →
      C * (N * log R) ≤ R → c₀ * R ≤ s → s ≤ s' → s' ≤ J * R → s' - s ≤ δ₀ * (δ * R) →
      ContinuousOn Z (Icc s s') → (∀ t ∈ Icc s s', both k g G t (Z t) = 0) →
      |(Z s).re| ≤ c * s / 2 → |(Z s).re| ≤ 11 / 10 * R → |(Z s).im| ≤ 11 / 10 * R →
      |(Z s').im - (Z s).im| ≤ η * (δ * R) := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hgen⟩ := exists_step_pair hk₀ hk₁
  refine ⟨δ₀, hδ₀, hδ₀1, fun δ η hδ hδ1 hδc hη ↦ ?_⟩
  obtain ⟨C, hC, hstep⟩ := hgen η hη
  set n := ⌈11 / (30 * δ)⌉₊ with hn
  have hn' : 11 / 10 ≤ 3 * δ * n := by
    have := Nat.le_ceil (11 / (30 * δ))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  set K : ℝ := 245 ^ n with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  refine ⟨max 1 (C * K / δ), le_max_left _ _, fun k κ A J E R N g G Z s s' hk hk' hA h h' hR
    hN hs hs0 hss hsJ hℓ hZ hZ0 hre hre' him ↦ ?_⟩
  have hR64 : 64 ≤ R := le_trans (by rw [le_div_iff₀ hδ]; linarith) hR
  have hR0 : 0 < R := by linarith
  have hr : 0 < δ * R := by positivity
  have hr1 : 1 ≤ δ * R := by rwa [div_le_iff₀ hδ, mul_comm] at hR
  have hlog : 0 ≤ N * log R := mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hs' : C * K / δ * (N * log R) ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog).trans hs
  have hok := scale_ok (by linarith) (by linarith) hδ (by linarith) (by linarith)
    (by linarith) hs'
  refine hstep g (refl G) k (δ * R) s s' (K * N) Z hk hk' (by nlinarith) hok hr1 hss hℓ h.heat
    h'.heat_refl (fun t ht ↦ ⟨0, 0, ?_⟩) hZ hZ0
  have hs0' : 0 ≤ s := le_trans (by positivity) hs0
  have htJ : t ∈ Icc 0 (J * R) := ⟨hs0'.trans ht.1, ht.2.trans hsJ⟩
  have hmar : |(Z s).re| ≤ c * t - 32 * (δ * R) := by
    have e1 : c * s ≤ c * t := mul_le_mul_of_nonneg_left ht.1 hc.le
    have e2 : c * (c₀ * R) ≤ c * s := mul_le_mul_of_nonneg_left hs0 hc.le
    have e3 : 64 * δ * R ≤ c * c₀ * R := mul_le_mul_of_nonneg_right hδc hR0.le
    nlinarith
  have hmar' : |(Z s).re| + 32 * (δ * R) ≤ A * R := by nlinarith
  exact h.sized_common h' htJ hr (by linarith) n hmar hmar' (by nlinarith)

/-- The real part does not reach the level `4 R / 5`. -/
theorem right_bound {J : ℝ} (hk₁ : 0 < k₁) (hJ : 0 < J) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k c κ A E R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (t₁ : ℝ), 0 < k → k ≤ k₁ → 0 ≤ c →
      0 ≤ κ → 2 ≤ A → Half k c κ A J E R N g → Half k c κ A J E R N G → 64 ≤ R → 1 ≤ N →
      C * (N * log R) ≤ R → 0 ≤ t₁ → t₁ ≤ J * R → ContinuousOn Z (Icc 0 t₁) →
      (∀ t ∈ Icc (0 : ℝ) t₁, both k g G t (Z t) = 0) →
      (∀ t ∈ Icc 0 t₁, |(Z t).re| ≤ 11 / 10 * R ∧ |(Z t).im| ≤ 11 / 10 * R) →
      (Z 0).re ≤ 3 / 5 * R → (Z t₁).re ≤ 4 / 5 * R := by
  set η := 1 / (10 * (J * (1 + k₁) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by positivity)]
    have : 0 < J * (1 + k₁) := by positivity
    linarith
  obtain ⟨C, hC, hstep⟩ := solo_step (δ := 1 / 64) hk₁ (by norm_num) le_rfl hη0 hη1
  refine ⟨C, hC, fun k c κ A E R N g G Z t₁ hk hk' hc hκ hA h h' hR hN hsm ht₁ htJ hZ hZ0 hb h0 ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  by_contra hcon
  push_neg at hcon
  have hre : ContinuousOn (fun t ↦ (Z t).re) (Icc 0 t₁) :=
    Complex.continuous_re.comp_continuousOn hZ
  obtain ⟨t₀, ht₀, h1, h2⟩ := exists_last (φ := fun t ↦ -(Z t).re) (ρ := -(13 / 20 * R)) ht₁
    hre.neg (by linarith) (by linarith)
  have hsub : Icc t₀ t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht₀.1
  have h3 := many_steps (φ := fun t ↦ (Z t).re) (ℓ := 1 / 64 * R / (1 + k₁))
    (β := η * (1 / 64 * R)) ht₀.2 (by positivity) (by positivity) fun s hs s' hs' hss hℓ ↦ by
      have hsub' : Icc s s' ⊆ Icc 0 t₁ := Icc_subset_Icc (ht₀.1.trans hs.1) hs'.2
      have h4 := h2 s hs
      have h5 := hstep k c κ A J E R N g G Z s s' hk hk' hc hκ hA h h' (by norm_num; exact hR) hN
        hsm (ht₀.1.trans hs.1) hss (hs'.2.trans htJ) hℓ (hZ.mono hsub')
        (fun t ht ↦ hZ0 t (hsub' ht)) (by linarith) ((le_abs_self _).trans (hb s (hsub hs)).1)
        (hb s (hsub hs)).2
      have h6 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h5)
      have e : (Z s' + k * (s' - s) - Z s).re = (Z s').re + k * (s' - s) - (Z s).re := by
        simp [← Complex.ofReal_sub]
      rw [e] at h6
      have := mul_nonneg hk.le (sub_nonneg.mpr hss)
      linarith
  have h7 : ((t₁ - t₀) / (1 / 64 * R / (1 + k₁)) + 1) * (η * (1 / 64 * R)) ≤ R / 10 := by
    have e1 : (t₁ - t₀) / (1 / 64 * R / (1 + k₁)) ≤ 64 * (J * (1 + k₁)) := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ J * R := by linarith [ht₀.1]
        _ = _ := by field_simp
    calc _ ≤ (64 * (J * (1 + k₁)) + 64) * (η * (1 / 64 * R)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [hη]; field_simp
  linarith

/-- The imaginary part changes little at times comparable to the scale. -/
theorem late_im {J c₀ η : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hc : 0 < c) (hJ : 0 < J)
    (hc₀ : 0 < c₀) (hη : 0 < η) : ∃ C R₀ : ℝ, 1 ≤ C ∧ 64 ≤ R₀ ∧
    ∀ (k κ A E R N : ℝ) (g G : ℂ → ℂ → ℂ) (Z : ℝ → ℂ) (t₀ t₁ : ℝ), k₀ ≤ k → k ≤ k₁ →
      0 ≤ κ → 2 ≤ A → Half k c κ A J E R N g → Half k c κ A J E R N G → R₀ ≤ R → 1 ≤ N →
      C * (N * log R) ≤ R → c₀ * R ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ J * R → ContinuousOn Z (Icc t₀ t₁) →
      (∀ t ∈ Icc t₀ t₁, both k g G t (Z t) = 0) →
      (∀ t ∈ Icc t₀ t₁, |(Z t).re| ≤ 11 / 10 * R ∧ |(Z t).im| ≤ 11 / 10 * R) →
      |(Z t₁).im - (Z t₀).im| ≤ η * R := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hgen⟩ := pair_step hk₀ hk₁ hc hc₀
  set δ := min (1 / 64) (c * c₀ / 64) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 64 := min_le_left _ _
  have hδc : 64 * δ ≤ c * c₀ := by
    have : δ ≤ c * c₀ / 64 := min_le_right _ _
    linarith
  set ν := min (1 / 2) (η / (J * (1 + k₁) / δ₀ + 1)) with hν
  have hν0 : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν1 : ν < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨C₁, hC₁, hsolo⟩ := solo_step hk₁ hδ0 hδ1 hν0 hν1
  obtain ⟨C₂, hC₂, hpair⟩ := hgen δ ν hδ0 hδ1 hδc hν0
  refine ⟨max C₁ C₂, 1 / δ, hC₁.trans (le_max_left _ _), by rw [le_div_iff₀ hδ0]; linarith,
    fun k κ A E R N g G Z t₀ t₁ hk hk' hκ hA h h' hR hN hs ht₀ htt htJ hZ hZ0 hb ↦ ?_⟩
  have hR64 : 64 ≤ R := le_trans (by rw [le_div_iff₀ hδ0]; linarith) hR
  have hR0 : 0 < R := by linarith
  have hk0 : 0 < k := hk₀.trans_le hk
  have hlog : 0 ≤ N * log R := mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hs1 := (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hlog).trans hs
  have hs2 := (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hlog).trans hs
  have ht00 : 0 ≤ t₀ := le_trans (by positivity) ht₀
  set ℓ := δ₀ * (δ * R) / (1 + k₁) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ δ₀ * (δ * R) := div_le_self (by positivity) (by linarith)
  have hℓ2 : ℓ ≤ δ * R / (1 + k₁) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hδ₀1) (by positivity)
  have key (s : ℝ) (hs : s ∈ Icc t₀ t₁) (s' : ℝ) (hs' : s' ∈ Icc t₀ t₁) (hss : s ≤ s')
      (hd : s' - s ≤ ℓ) : |(Z s').im - (Z s).im| ≤ ν * (δ * R) := by
    have hsub' : Icc s s' ⊆ Icc t₀ t₁ := Icc_subset_Icc hs.1 hs'.2
    have hs0 : 0 ≤ s := ht00.trans hs.1
    have hsc : 32 * (δ * R) ≤ c * s / 2 := by
      have e2 : c * (c₀ * R) ≤ c * s := mul_le_mul_of_nonneg_left (ht₀.trans hs.1) hc.le
      have e3 : 64 * δ * R ≤ c * c₀ * R := mul_le_mul_of_nonneg_right hδc hR0.le
      nlinarith
    have him {W : ℝ → ℂ} (hW : ‖W s' + k * (s' - s) - W s‖ ≤ ν * (δ * R)) :
        |(W s').im - (W s).im| ≤ ν * (δ * R) := by
      have e : (W s' + k * (s' - s) - W s).im = (W s').im - (W s).im := by
        simp [← Complex.ofReal_sub]
      rw [← e]
      exact (Complex.abs_im_le_norm _).trans hW
    rcases le_or_gt |(Z s).re| (c * s / 2) with h1 | h1
    · exact hpair k κ A J E R N g G Z s s' hk hk' hA h h' hR hN hs2 (ht₀.trans hs.1) hss
        (hs'.2.trans htJ) (hd.trans hℓ1) (hZ.mono hsub') (fun t ht ↦ hZ0 t (hsub' ht)) h1
        (hb s hs).1 (hb s hs).2
    rcases le_total 0 (Z s).re with h2 | h2
    · rw [abs_of_nonneg h2] at h1
      exact him (hsolo k c κ A J E R N g G Z s s' hk0 hk' hc.le hκ hA h h' hR hN hs1 hs0 hss
        (hs'.2.trans htJ) (hd.trans hℓ2) (hZ.mono hsub') (fun t ht ↦ hZ0 t (hsub' ht))
        (by linarith) ((le_abs_self _).trans (hb s hs).1) (hb s hs).2)
    · rw [abs_of_nonpos h2] at h1
      have h3 := him (W := fun t ↦ -conj (Z t)) (hsolo k c κ A J E R N G g (fun t ↦ -conj (Z t))
        s s' hk0 hk' hc.le hκ hA h' h hR hN hs1 hs0 hss (hs'.2.trans htJ) (hd.trans hℓ2)
        (Complex.continuous_conj.comp_continuousOn (hZ.mono hsub')).neg
        (fun t ht ↦ h.both_swap h' (hZ0 t (hsub' ht)))
        (by simp only [Complex.neg_re, Complex.conj_re]; linarith)
        (by simp only [Complex.neg_re, Complex.conj_re]
            linarith [neg_abs_le (Z s).re, (hb s hs).1]) (by simpa using (hb s hs).2))
      simpa using h3
  have hcount : ((t₁ - t₀) / ℓ + 1) * (ν * (δ * R)) ≤ η * R := by
    have e1 : (t₁ - t₀) / ℓ ≤ J * (1 + k₁) / (δ₀ * δ) := by
      rw [div_le_iff₀ hℓ0]
      calc _ ≤ J * R := by linarith
        _ = _ := by rw [hℓ]; field_simp
    have e2 : ν * (J * (1 + k₁) / δ₀ + 1) ≤ η := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    calc _ ≤ (J * (1 + k₁) / (δ₀ * δ) + 1 / δ) * (ν * (δ * R)) := by
          refine mul_le_mul_of_nonneg_right (add_le_add e1 ?_) (by positivity)
          rw [le_div_iff₀ hδ0]; linarith
      _ = ν * (J * (1 + k₁) / δ₀ + 1) * R := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 hR0.le
  rw [abs_le]
  constructor
  · have h1 := many_steps (φ := fun t ↦ -(Z t).im) htt hℓ0 (β := ν * (δ * R)) (by positivity)
      fun s hs s' hs' hss hd ↦ by linarith [neg_abs_le ((Z s').im - (Z s).im), key s hs s' hs' hss hd]
    linarith
  · have h1 := many_steps (φ := fun t ↦ (Z t).im) htt hℓ0 (β := ν * (δ * R)) (by positivity)
      fun s hs s' hs' hss hd ↦ by linarith [le_abs_self ((Z s').im - (Z s).im), key s hs s' hs' hss hd]
    linarith

end MMSE.Bounded
