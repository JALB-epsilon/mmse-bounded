import Bounded.Displace
import Bounded.Transfer
import Bounded.Confine

/-! Zeros do not escape in finite time, uniformly over heat solutions with a linear size bound. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

theorem Joint.mono {g : ℂ → ℂ → ℂ} {I J U V : Set ℂ} (h : Joint g I U) (hJ : J ⊆ I)
    (hV : V ⊆ U) : Joint g J V :=
  ⟨h.cont.mono (prod_mono hJ hV), fun z hz ↦ (h.time z (hV hz)).mono hJ,
    fun t ht ↦ (h.space t (hJ ht)).mono hV⟩

theorem Heat.mono_space {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} {I U V : Set ℂ} (h : Heat g a a₀ I U)
    (hV : V ⊆ U) : Heat g a a₀ I V :=
  ⟨h.joint.mono Subset.rfl hV, fun t ht z hz ↦ h.eq t ht z (hV hz)⟩

/-- An entire solution with size at most `exp (L R)` on discs of radius comparable to `R`. -/
structure Tame (g : ℂ → ℂ → ℂ) (T₀ T₁ L : ℝ) : Prop where
  heat : Heat g 0 0 univ univ
  size : ∀ t ∈ Icc T₀ T₁, ∀ R, 1 ≤ R → Sized (g t) 0 R 0 (L * R)

variable {g : ℂ → ℂ → ℂ} {T₀ T₁ L : ℝ}

theorem Tame.represented (h : Tame g T₀ T₁ L) (hL : 1 ≤ L) {t : ℝ} (ht : t ∈ Icc T₀ T₁) {R : ℝ}
    (hR : 1 ≤ R) : Represented (g t) 0 (3 * R) ⌊10 * (L * R)⌋₊ (24 * L) := by
  have hR0 : 0 < R := by linarith
  refine ((h.size t ht R hR).represented hR0 (by positivity)).mono (by linarith) le_rfl ?_
  rw [div_le_iff₀ hR0]
  linarith

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

theorem eventually_log_small {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, A * log (1 + c * R ^ 2) ≤ R / 8 := by
  have h1 := (Real.isLittleO_log_id_atTop).bound (show (0 : ℝ) < 1 / (32 * A) by positivity)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (16 * A * log (1 + c))] with R h2 h3 h4
  have hR : 0 < R := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg hR.le] at h2
  have h5 : log (1 + c * R ^ 2) ≤ log (1 + c) + 2 * log R := by
    have e : log (1 + c) + 2 * log R = log ((1 + c) * R ^ 2) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  have h6 : A * (2 * log R) ≤ R / 16 := by
    calc A * (2 * log R) ≤ A * (2 * (1 / (32 * A) * R)) := by gcongr
      _ = R / 16 := by field_simp; norm_num
  calc A * log (1 + c * R ^ 2) ≤ A * (log (1 + c) + 2 * log R) := by gcongr
    _ ≤ R / 8 := by nlinarith

/-- In a fixed time a zero at a large distance cannot double its distance. -/
theorem exists_stay (hL : 1 ≤ L) : ∃ δ R₀ : ℝ, 0 < δ ∧ 1 ≤ R₀ ∧
    ∀ (g : ℂ → ℂ → ℂ) (T₀ T₁ t₀ t₁ R : ℝ) (Z : ℝ → ℂ), Tame g T₀ T₁ L → T₀ ≤ t₀ → t₁ ≤ T₁ →
      t₁ - t₀ ≤ δ → R₀ ≤ R → ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) →
      ‖Z t₀‖ ≤ R / 2 → ∀ t ∈ Icc t₀ t₁, ‖Z t‖ ≤ R := by
  obtain ⟨C, hC, hdis⟩ := exists_displacement
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (eventually_log_small (A := 10 * L * C) (c := C) (by positivity) hC)
  refine ⟨1 / (8 * C * (1 + 34 * L)), max R₁ 1, by positivity, le_max_right _ _,
    fun g T₀ T₁ t₀ t₁ R Z hg h0 h1 hδ hR hZ hZ0 hs ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRp : 0 < R := by linarith
  have key := confined (c := 0) (ρ := R) hZ (by rw [sub_zero]; linarith) fun t ht hin hcon ↦ ?_
  · intro t ht
    simpa using key t ht
  have hsub : Icc t₀ t ⊆ Icc T₀ T₁ := fun s hs ↦ ⟨h0.trans hs.1, hs.2.trans (ht.2.trans h1)⟩
  have h2 := hdis g 0 0 univ 0 R t₀ t (24 * L) (1 / R) ⌊10 * (L * R)⌋₊ Z hRp (by positivity)
    (by positivity) ht.1 isOpen_univ (fun _ _ ↦ mem_univ _)
    (hg.heat.mono_space (subset_univ _))
    (fun s hs ↦ hg.represented hL (hsub hs) hR1) (hZ.mono (Icc_subset_Icc_right ht.2)) hin
    fun s hs ↦ hZ0 s ⟨hs.1, hs.2.trans ht.2⟩
  have hN : ((⌊10 * (L * R)⌋₊ : ℕ) : ℝ) ≤ 10 * (L * R) := Nat.floor_le (by positivity)
  have h3 := hR₁ R ((le_max_left _ _).trans hR)
  have hlog : 0 ≤ log (1 + C * R ^ 2) := Real.log_nonneg (by nlinarith [mul_pos hC (pow_pos hRp 2)])
  have h4 : ((⌊10 * (L * R)⌋₊ : ℕ) : ℝ) * (1 / R) ≤ 10 * L := by
    rw [mul_one_div, div_le_iff₀ hRp]
    linarith
  have h5 : C * R / (1 / R) = C * R ^ 2 := by field_simp
  have h6 : 1 / (1 / R) = R := one_div_one_div R
  rw [h5, h6, norm_zero, add_zero] at h2
  have h7 : ((⌊10 * (L * R)⌋₊ : ℕ) : ℝ) / R ≤ 10 * L := by rwa [mul_one_div] at h4
  have h8 : t - t₀ ≤ 1 / (8 * C * (1 + 34 * L)) := by linarith [ht.2]
  have h9 : 0 ≤ t - t₀ := by linarith [ht.1]
  have h10 : C * ((R + 24 * L + ((⌊10 * (L * R)⌋₊ : ℕ) : ℝ) / R) * (t - t₀)) ≤ R / 8 := by
    calc C * ((R + 24 * L + ((⌊10 * (L * R)⌋₊ : ℕ) : ℝ) / R) * (t - t₀))
        ≤ C * ((R * (1 + 34 * L)) * (1 / (8 * C * (1 + 34 * L)))) := by
          gcongr
          nlinarith
      _ = R / 8 := by field_simp
  have h11 : C * (((⌊10 * (L * R)⌋₊ : ℕ) : ℝ) * (1 / R) * log (1 + C * R ^ 2)) ≤ R / 8 := by
    calc _ ≤ C * (10 * L * log (1 + C * R ^ 2)) := by gcongr
      _ = 10 * L * C * log (1 + C * R ^ 2) := by ring
      _ ≤ _ := h3
  have h12 : ‖Z t₀ - Z t‖ ≤ R / 4 := by
    refine h2.trans ?_
    rw [mul_add]
    linarith
  rw [sub_zero] at hcon
  have h13 := norm_sub_norm_le (Z t) (Z t₀)
  rw [norm_sub_rev] at h13
  linarith

/-- A bound on a compact time interval, depending only on the size and the initial distance. -/
theorem exists_bound (hL : 1 ≤ L) (T₀ T₁ r : ℝ) : ∃ R : ℝ, 1 ≤ R ∧
    ∀ (g : ℂ → ℂ → ℂ) (t₁ : ℝ) (Z : ℝ → ℂ), Tame g T₀ T₁ L → t₁ ≤ T₁ →
      ContinuousOn Z (Icc T₀ t₁) → (∀ t ∈ Icc T₀ t₁, g t (Z t) = 0) → ‖Z T₀‖ ≤ r →
      ∀ t ∈ Icc T₀ t₁, ‖Z t‖ ≤ R := by
  obtain ⟨δ, R₀, hδ, hR₀, hstay⟩ := exists_stay hL
  set ρ := max R₀ r with hρ
  have hρ1 : 1 ≤ ρ := hR₀.trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_nat_ge ((T₁ - T₀) / δ)
  have hn' : T₁ ≤ T₀ + n * δ := by
    rw [div_le_iff₀ hδ] at hn
    linarith
  refine ⟨2 ^ n * ρ, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hρ1,
    fun g t₁ Z hg h1 hZ hZ0 hr ↦ ?_⟩
  have key (k : ℕ) : ∀ t ∈ Icc T₀ t₁, t ≤ T₀ + k * δ → ‖Z t‖ ≤ 2 ^ k * ρ := by
    induction k with
    | zero =>
      intro t ht h
      have : t = T₀ := le_antisymm (by simpa using h) ht.1
      rw [this, pow_zero, one_mul]
      exact hr.trans (le_max_right _ _)
    | succ k ih =>
      intro t ht h
      have hpk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rcases le_total t (T₀ + k * δ) with h2 | h2
      · refine (ih t ht h2).trans ?_
        rw [pow_succ]
        nlinarith
      have hs : T₀ + k * δ ∈ Icc T₀ t₁ := ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ.le],
        h2.trans ht.2⟩
      have hsub : Icc (T₀ + k * δ) t ⊆ Icc T₀ t₁ := Icc_subset_Icc hs.1 ht.2
      refine hstay g T₀ T₁ (T₀ + k * δ) t (2 ^ (k + 1) * ρ) Z hg hs.1 (ht.2.trans h1) ?_ ?_
        (hZ.mono hsub) (fun s hs ↦ hZ0 s (hsub hs)) ?_ t (right_mem_Icc.mpr h2)
      · push_cast at h
        linarith
      · have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        have h3 : R₀ ≤ ρ := le_max_left _ _
        nlinarith
      · refine (ih _ hs le_rfl).trans (le_of_eq ?_)
        rw [pow_succ]
        ring
  exact fun t ht ↦ key n t ht (ht.2.trans (h1.trans hn'))

/-- A common modulus of continuity for zeros in a fixed disc. -/
theorem exists_modulus (hL : 1 ≤ L) {R η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (g : ℂ → ℂ → ℂ) (T₀ T₁ t₀ t₁ : ℝ) (Z : ℝ → ℂ), Tame g T₀ T₁ L → T₀ ≤ t₀ → t₁ ≤ T₁ →
      t₀ ≤ t₁ → t₁ - t₀ ≤ δ → ContinuousOn Z (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, g t (Z t) = 0) →
      (∀ t ∈ Icc t₀ t₁, ‖Z t‖ ≤ R) → ‖Z t₀ - Z t₁‖ ≤ η := by
  obtain ⟨C, hC, hdis⟩ := exists_displacement
  set r := max R 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  set N : ℕ := ⌊10 * (L * r)⌋₊ with hN
  have h1 : Tendsto (fun α : ℝ ↦ C * (N * (2 * √(α ^ 2 + C * r * α)))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun α : ℝ ↦ C * (N * (2 * √(α ^ 2 + C * r * α))) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨α, hα1, hα⟩ := ((h1.eventually (gt_mem_nhds (half_pos hη))).and
    self_mem_nhdsWithin).exists
  set Q := C * (1 / α + 24 * L + N / r) with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨η / (2 * Q), by positivity, fun g T₀ T₁ t₀ t₁ Z hg h0 h1 h01 hδ hZ hZ0 hZR ↦ ?_⟩
  have h2 := hdis g 0 0 univ 0 r t₀ t₁ (24 * L) α N Z hr0 hα
    (by positivity) h01 isOpen_univ (fun _ _ ↦ mem_univ _)
    (hg.heat.mono_space (subset_univ _))
    (fun s hs ↦ hg.represented hL ⟨h0.trans hs.1, hs.2.trans h1⟩ hr1) hZ
    (fun t ht ↦ mem_closedBall_zero_iff.mpr ((hZR t ht).trans (le_max_left R 1))) hZ0
  have h3 : α * log (1 + C * r / α) ≤ 2 * √(α ^ 2 + C * r * α) := by
    have h4 := log_le_two_sqrt (show 0 < 1 + C * r / α by positivity)
    have h5 : √(α ^ 2 + C * r * α) = α * √(1 + C * r / α) := by
      have : α ^ 2 + C * r * α = α ^ 2 * (1 + C * r / α) := by field_simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
    rw [h5]
    nlinarith
  rw [norm_zero, add_zero] at h2
  have h6 : C * ((1 / α + 24 * L + N / r) * (t₁ - t₀)) ≤ η / 2 := by
    calc _ = Q * (t₁ - t₀) := by rw [hQ]; ring
      _ ≤ Q * (η / (2 * Q)) := by gcongr
      _ = η / 2 := by field_simp
  have h7 : C * (N * α * log (1 + C * r / α)) ≤ η / 2 := by
    refine le_trans ?_ hα1.le
    rw [mul_assoc (N : ℝ)]
    gcongr
  refine h2.trans ?_
  rw [mul_add]
  linarith

end MMSE.Bounded
