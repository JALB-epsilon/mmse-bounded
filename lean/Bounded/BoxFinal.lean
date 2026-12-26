import Bounded.BoxLaw

/-! Zeros of the solution stay at bounded distance from the balance point. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt.Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

theorem log_scale_le {M ρ : ℝ} (hM : 0 ≤ M) (hρ : M + 2 ≤ ρ) :
    log (2 + M * ρ) ≤ 2 * log ρ := by
  have h1 : log (ρ ^ 2) = 2 * log ρ := by rw [log_pow]; norm_num
  rw [← h1]
  have : 0 ≤ M * ρ := mul_nonneg hM (by linarith)
  exact log_le_log (by linarith) (by nlinarith)

/-- The hypothesis `box` of the passage argument, with the scale `M` and the window `H`. -/
theorem box (h : Balance p n K b a a') {z : ℝ → ℂ} {T₀ : ℝ} (hz : ContinuousOn z (Ici T₀))
    (hz0 : ∀ T, T₀ ≤ T → whole p n T (z T) = 0) {v : ℝ → ℝ} {T₂ : ℝ}
    (hv : ∀ t, T₂ ≤ t → v t = spread p n a t) :
    ∃ (M : ℝ) (H : ℕ), 0 < M ∧ ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∃ ρ₀ T₁, ∀ ρ T : ℝ, ρ₀ ≤ ρ →
      T₁ ≤ T - (H + 3) * (M * ρ) → M * ρ * window v H (M * ρ) T * log ρ ≤ c * ρ →
      (∀ t ∈ Icc (T - 3 * (M * ρ)) T, gap z a t ≤ 2 * ρ) →
      ∀ s ∈ Icc (T - M * ρ) T,
        |gap z a s - gap z a T| ≤ C * (M * ρ * window v H (M * ρ) T) * log ρ := by
  have hK := h.pos
  obtain ⟨η, hη0, hη1, hηK⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 100 ∧ 32 * η ≤ K / 2 :=
    ⟨min (1 / 100) (K / 64), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 100) (K / 64)]⟩
  obtain ⟨H₁, C₁, c₁, hH₁, hC₁, hc₁, -, hbox⟩ := exists_box (k₀ := K / 2) (k₁ := 2 * K)
    (by positivity) (by linarith) hη0 hη1 hηK
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 8 / η := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hηM : η * M = 8 := by rw [hM]; field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + 4 / K) * H₁ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨H, hH⟩ := exists_nat_ge (Q + 1)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = twoCost K (K / 8) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE, twoCost]; positivity
  obtain ⟨T₁, hT₁, hlate⟩ := h.late (η := min (K / 8) (η / 12)) (by positivity)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 1 / (2 * K) + (K + K / 8) := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  refine ⟨M, H, hM0, C₁ * (E * Q * 2) + C₂ * Q, c₁ * M / (4 * E * Q), by positivity,
    by positivity, max (exp 1) (max (M + 2) (1 / M)), max T₁ (max T₀ T₂),
    fun ρ T hρ hT hcost hgap s hs ↦ ?_⟩
  have hρ1 : exp 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2 : M + 2 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρ3 : 1 / M ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hlogρ : 1 ≤ log ρ := by rw [le_log_iff_exp_le hρ0]; exact hρ1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = M * ρ := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [div_le_iff₀ hM0] at hρ3
    linarith
  rw [← hD] at hT hcost hgap hs ⊢
  have hT1 : T₁ ≤ T - (H + 3) * D := (le_max_left _ _).trans hT
  have hT2 : T₀ ≤ T - (H + 3) * D := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT3 : T₂ ≤ T - (H + 3) * D := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hHD : Q * D + D ≤ H * D := by
    have := mul_le_mul_of_nonneg_right hH (show 0 ≤ D by linarith)
    linarith
  have hQD : 0 < Q * D := by positivity
  have hlogD : log (2 + D) ≤ 2 * log ρ := by rw [hD]; exact log_scale_le hM0.le hρ2
  have hlogD0 : 0 < log (2 + D) := log_pos (by linarith)
  -- the integral of the variances
  have hW : window v H D T = ∫ t in (T - H * D)..(T + H * D), spread p n a t := by
    refine intervalIntegral.integral_congr fun t ht ↦ hv t ?_
    rw [uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have hI : ∫ t in (T - Q * D - 1)..(T + Q * D), spread p n a t ≤ window v H D T := by
    rw [hW]
    exact h.integral_part h.continuousOn_spread (fun _ ↦ le_rfl) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hI0 : 0 ≤ ∫ t in (T - Q * D - 1)..(T + Q * D), spread p n a t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ h.spread_nonneg t
  generalize hWe : window v H D T = W at hcost hI ⊢
  have hW0 : 0 ≤ W := hI0.trans hI
  have hcost' : E * (Q * D * W) * log (2 + D) ≤ c₁ * D / 2 := by
    calc _ ≤ E * (Q * D * W) * (2 * log ρ) := mul_le_mul_of_nonneg_left hlogD (by positivity)
      _ = 2 * E * Q * (D * W * log ρ) := by ring
      _ ≤ 2 * E * Q * (c₁ * M / (4 * E * Q) * ρ) :=
          mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = _ := by rw [hD]; field_simp; norm_num
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e * log (2 + D) ≤ c₁ * D / 2 ∧
      C₁ * (e * log (2 + D)) ≤ ε := by
    refine ⟨min (c₁ * D / 2) (ε / C₁) / log (2 + D), by positivity, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hlogD0.ne']; exact min_le_left _ _
    · rw [div_mul_cancel₀ _ hlogD0.ne', mul_comm, ← le_div_iff₀ hC₁]; exact min_le_right _ _
  have hsub : Icc (T - 3 * D) T ⊆ Ici T₀ := fun t ht ↦ by
    have : 0 ≤ H * D := by positivity
    simp only [mem_Ici]; linarith [ht.1]
  have key := h.box_step (z := z) (T := T) (D := D) (q := Q * D) (ρ := ρ)
    (M := E * (Q * D * W) + e) hH₁ hbox hD1 (by rw [hQ]; ring) (by linarith)
    (fun t ht ↦ hlate t (by linarith)) (hz.mono hsub) (fun t ht ↦ hz0 t (hsub ht))
    (by rw [hD, ← mul_assoc, hηM]) hgap (by
      rw [← hE]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hQD.le) hE0.le
      linarith) (by positivity) (by rw [add_mul]; linarith) s hs
  refine key.trans ?_
  rw [← hC₂]
  have f1 : C₂ * (Q * D * ∫ t in (T - Q * D - 1)..(T + Q * D), spread p n a t) ≤
      C₂ * Q * (D * W) * log ρ := by
    calc _ ≤ C₂ * (Q * D * W) := by gcongr
      _ = C₂ * Q * (D * W) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogρ (by positivity)
  have f2 : C₁ * (E * (Q * D * W) * log (2 + D)) ≤ C₁ * (E * Q * 2) * (D * W) * log ρ := by
    calc _ ≤ C₁ * (E * (Q * D * W) * (2 * log ρ)) := by gcongr
      _ = _ := by ring
  calc _ = C₁ * (E * (Q * D * W) * log (2 + D)) + C₁ * (e * log (2 + D)) +
        C₂ * (Q * D * ∫ t in (T - Q * D - 1)..(T + Q * D), spread p n a t) := by ring
    _ ≤ C₁ * (E * Q * 2) * (D * W) * log ρ + ε + C₂ * Q * (D * W) * log ρ :=
        add_le_add (add_le_add f2 he2) f1
    _ = _ := by ring

/-- Every continuous zero of the solution stays at bounded distance from the balance point, when
the total variance at the balance point is integrable. -/
theorem zero_bounded (h : Balance p n K b a a') {z : ℝ → ℂ} {T₀ T₂ : ℝ}
    (hz : ContinuousOn z (Ici T₀)) (hz0 : ∀ T, T₀ ≤ T → whole p n T (z T) = 0) (hT₂ : b < T₂)
    (hint : IntegrableOn (spread p n a) (Ici T₂)) :
    ∃ B, ∀ T, T₀ ≤ T → T₂ ≤ T → gap z a T ≤ B := by
  let v : ℝ → ℝ := (Ici T₂).indicator (spread p n a)
  have hv (t : ℝ) (ht : T₂ ≤ t) : v t = spread p n a t := indicator_of_mem (mem_Ici.mpr ht) _
  have hvi : Integrable v := (integrable_indicator_iff measurableSet_Ici).mpr hint
  have hv0 (t : ℝ) : 0 ≤ v t := indicator_nonneg (fun s _ ↦ h.spread_nonneg s) t
  -- the balance point is continuous only after the time `b`
  obtain ⟨T₃, hT₃⟩ : ∃ T₃ : ℝ, T₃ = max T₀ T₂ := ⟨_, rfl⟩
  have h30 : T₀ ≤ T₃ := by rw [hT₃]; exact le_max_left _ _
  have h32 : T₂ ≤ T₃ := by rw [hT₃]; exact le_max_right _ _
  have hz' : ContinuousOn z (Ici T₃) := hz.mono (Ici_subset_Ici.mpr h30)
  have hz0' (T : ℝ) (hT : T₃ ≤ T) := hz0 T (h30.trans hT)
  let q : ℝ → ℝ := fun t ↦ gap z a (max t T₃)
  have hq : Continuous q := by
    have hm : Continuous fun t : ℝ ↦ max t T₃ := by fun_prop
    have c1 : Continuous fun t : ℝ ↦ z (max t T₃) :=
      hz'.comp_continuous hm fun t ↦ mem_Ici.mpr (le_max_right _ _)
    have hac : ContinuousOn a (Ici T₃) := fun t ht ↦
      (h.shift t (hT₂.trans_le (h32.trans ht))).continuousAt.continuousWithinAt
    have c2 : Continuous fun t : ℝ ↦ a (max t T₃) :=
      hac.comp_continuous hm fun t ↦ mem_Ici.mpr (le_max_right _ _)
    exact ((Complex.continuous_re.comp c1).sub c2).abs.max (Complex.continuous_im.comp c1).abs
  have hqe {t : ℝ} (ht : T₃ ≤ t) : q t = gap z a t := by simp only [q, max_eq_left ht]
  obtain ⟨M, H, hM, C, c, hC, hc, ρ₁, T₁, hbox⟩ := h.box hz' hz0' hv
  obtain ⟨L, hL, ε, hε, ρ₂, T₄, hinit⟩ :=
    h.initial (J := (H + 3) * M) hz' hz0' (by positivity)
  obtain ⟨B, hB⟩ := bounded_of_passages (T₀ := T₃) (J := (H + 3) * M) (L := L) (M := M) (H := H)
    hq hvi hv0 hM hL le_rfl
    ⟨ε, hε, max ρ₂ 1, max T₄ T₃, fun ρ S s hρ hS hs hsJ hcost hS1 hS2 ↦ by
      have hS3 : T₃ ≤ S := (le_max_right _ _).trans hS
      rw [hqe (by linarith)]
      refine hinit ρ S s ((le_max_left _ _).trans hρ) ((le_max_left _ _).trans hS) hs hsJ ?_
        (by rwa [hqe hS3] at hS1) fun t ht ↦ by
          have := hS2 t ht; rwa [hqe (hS3.trans ht.1)] at this
      have e1 : startCost v L ρ S = startCost (spread p n a) L ρ S := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        by_cases ht : S ≤ t ∧ t ≤ S + L * ρ
        · rw [hv t (h32.trans (hS3.trans ht.1))]
        · rw [if_neg ht, zero_mul, zero_mul]
      rwa [e1] at hcost⟩
    ⟨C, c, hC, hc, max ρ₁ 0, max T₁ T₃, fun ρ T hρ hT hcost hq2 s hs ↦ by
      have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans hρ
      have hMρ : 0 ≤ M * ρ := by positivity
      have hHM : 0 ≤ H * (M * ρ) := by positivity
      have hT3 : T₃ ≤ T - (H + 3) * (M * ρ) := (le_max_right _ _).trans hT
      rw [hqe (by linarith [hs.1]), hqe (by linarith)]
      exact hbox ρ T ((le_max_left _ _).trans hρ) ((le_max_left _ _).trans hT) hcost
        (fun t ht ↦ by have := hq2 t ht; rwa [hqe (by linarith [ht.1])] at this) s hs⟩
  refine ⟨B, fun T h1 h2 ↦ ?_⟩
  have hT : T₃ ≤ T := by rw [hT₃]; exact max_le h1 h2
  rw [← hqe hT]
  exact hB T hT

end MMSE.Bounded.Tilt.Balance
