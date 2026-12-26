import Bounded.RightSide

/-! The real part of a zero moves little during an interval with few nearby zeros of the two
factors. Away from the line of equal size the zero would follow one of the two drifts, and
this contradicts the bound known from the longer interval. -/

noncomputable section
open Set Metric Real

namespace MMSE.Bounded

theorem Represented.reflect {G : ℂ → ℂ} {c : ℂ} {ρ b : ℝ} {N : ℕ}
    (h : Represented G c ρ N b) : Represented (fun z ↦ G (-z)) (-c) ρ N b := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  have hm {z : ℂ} (hz : z ∈ ball (-c) ρ) : -z ∈ ball c ρ := by
    rw [mem_ball_iff_norm] at hz ⊢
    rwa [show -z - c = -(z - -c) by ring, norm_neg]
  have h1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨n, fun i ↦ -p i, fun z ↦ (-1) ^ n * k (-z), hn,
    (hd.comp (by fun_prop) fun z hz ↦ hm hz).const_mul _, fun z hz ↦ ?_,
    fun z hz ↦ mul_ne_zero h1 (h0 _ (hm hz)), fun z hz ↦ ?_⟩
  · dsimp only
    rw [heq _ (hm hz), ← mul_assoc]
    congr 1
    have h2 : ∀ i : Fin n, -z - p i = (z - -p i) * -1 := fun i ↦ by ring
    rw [Finset.prod_congr rfl fun i _ ↦ h2 i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · have h2 : logDeriv (fun z ↦ (-1 : ℂ) ^ n * k (-z)) z = -logDeriv k (-z) := by
      rw [logDeriv_const_mul z _ h1, logDeriv_apply, logDeriv_apply, deriv_comp_neg, neg_div]
    rw [h2, norm_neg]
    exact hk _ (hm hz)

theorem peak_reflect (G : ℂ → ℂ) (c : ℂ) (ρ : ℝ) :
    peak (fun z ↦ G (-z)) (-c) ρ = peak G c ρ := by
  unfold peak
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-z, ?_, rfl⟩
    rw [mem_closedBall_iff_norm] at hz ⊢
    rwa [show -z - c = -(z - -c) by ring, norm_neg]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-z, ?_, by simp⟩
    rw [mem_closedBall_iff_norm] at hz ⊢
    rwa [show -z - -c = -(z - c) by ring, norm_neg]

theorem edge_reflect (k : ℝ) (g₁ g₂ : ℂ → ℂ → ℂ) (c : ℂ) (ρ T : ℝ) :
    edge k (refl g₂) (refl g₁) (-c) ρ T = -edge k g₁ g₂ c ρ T := by
  unfold edge refl
  rw [peak_reflect, peak_reflect]
  ring

theorem exists_right_bound {k₀ k₁ η : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hηk : 5 * η ≤ k₀) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k d T b : ℝ) (n : ℕ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ → 1 ≤ d → 1 ≤ n →
      n * log (2 + d) ≤ ε * d → 0 ≤ b → b ≤ ε →
      Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₁ t) (Z T) d n b) →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₂ t) (Z T) d n b) →
      ContinuousOn Z (Icc (T - 3 * d) T) →
      (∀ t ∈ Icc (T - 3 * d) T,
        Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * d) T, |(Z t).re - (Z T).re| ≤ 2 * η * d) →
      (∀ t ∈ Icc (T - 3 * d) T, |(Z t).im - (Z T).im| ≤ η * d) →
      ∀ t ∈ Icc (T - 2 * d) T, (Z t).re ≤ edge k g₁ g₂ (Z T) (d / 4) T + η / 4 * d := by
  obtain ⟨ε₁, hε₁, hε₁', hright⟩ := exists_right_rep (θ := η / 8) hk₀ hk₁ (by positivity)
    (by linarith)
  obtain ⟨ε₂, hε₂, hfollow⟩ := exists_follow (L := 2560 / k₀) (by positivity)
  refine ⟨min ε₁ (min ε₂ (min (ε₂ * (η / 512)) (η / 512))), by positivity,
    (min_le_left _ _).trans hε₁', fun g₁ g₂ k d T b n Z hk hk' hd hn hnd hb hbε h₁ h₂ hr₁ hr₂
      hZ hZ0 hX hY t₀ ht₀ ↦ ?_⟩
  set ε := min ε₁ (min ε₂ (min (ε₂ * (η / 512)) (η / 512))) with hε
  have e1 : ε ≤ ε₁ := min_le_left _ _
  have e2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ ε₂ * (η / 512) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ η / 512 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := one_le_log_two_add hd
  have hnd' : n ≤ ε * d := (le_mul_of_one_le_right (by positivity) hlog).trans hnd
  by_contra! hcon
  set τ := 5 * η * d / k with hτ
  have hkτ : k * τ = 5 * η * d := by rw [hτ]; field_simp
  have hτ0 : 0 ≤ τ := by positivity
  have hτd : τ ≤ d := by
    rw [hτ, div_le_iff₀ hk0]
    nlinarith
  have hsub : Icc (t₀ - τ) t₀ ⊆ Icc (T - 3 * d) T :=
    Icc_subset_Icc (by linarith [ht₀.1]) ht₀.2
  have ht₀' : t₀ ∈ Icc (T - 3 * d) T := hsub ⟨by linarith, le_rfl⟩
  set r := η / 8 * d / 64 with hr
  have hrd : r = η / 512 * d := by rw [hr]; ring
  have hr1 : 1 ≤ r := by
    rw [hrd]
    calc (1 : ℝ) ≤ n := hn1
      _ ≤ ε * d := hnd'
      _ ≤ _ := mul_le_mul_of_nonneg_right e4 hd0.le
  have hrle : r ≤ d := by rw [hrd]; nlinarith
  have hre : ∀ t ∈ Icc (t₀ - τ) t₀, Represented (lead k g₁ g₂ t) (Z t₀ - k * (t - t₀)) (6 * r)
      (80 * n) (192 * n / r + b) := fun t ht ↦ by
    have hs0 : 0 ≤ t₀ - t := by linarith [ht.2]
    have hsτ : t₀ - t ≤ τ := by linarith [ht.1]
    refine hright g₁ g₂ k d T b n (Z T) hk hk' hd0 hn
      (hnd'.trans (mul_le_mul_of_nonneg_right e1 hd0.le)) hb (hbε.trans e1) h₁ h₂ hr₁ hr₂ t
      (hsub ht) _ ?_ ?_
    · have h1 : ‖Z t₀ - Z T‖ ≤ 3 * η * d := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [Complex.sub_re, Complex.sub_im]
        linarith [hX t₀ ht₀', hY t₀ ht₀']
      have h2 : ‖(k : ℂ) * (t - t₀)‖ ≤ 5 * η * d := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos hk0, abs_sub_comm, abs_of_nonneg hs0, ← hkτ]
        exact mul_le_mul_of_nonneg_left hsτ hk0.le
      calc _ = ‖(Z t₀ - Z T) - k * (t - t₀)‖ := by congr 1; ring
        _ ≤ 3 * η * d + 5 * η * d := (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ ≤ _ := by nlinarith
    · have h1 : (Z t₀ - k * (t - t₀)).re = (Z t₀).re + k * (t₀ - t) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
        ring
      rw [h1]
      have h2 : 0 ≤ k * (t₀ - t) := by positivity
      have h3 : 0 ≤ η * d := by positivity
      linarith
  have h1 := hfollow (lead k g₁ g₂) k r t₀ τ b n Z hr1 hn hτ0 (by
      rw [hτ, hrd, div_le_iff₀ hk0]
      calc 5 * η * d = 2560 / k₀ * (η / 512 * d) * k₀ := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)) (by
      calc n * log (2 + r) ≤ n * log (2 + d) :=
            mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)
        _ ≤ ε * d := hnd
        _ ≤ ε₂ * (η / 512) * d := mul_le_mul_of_nonneg_right e3 hd0.le
        _ = _ := by rw [hrd]; ring) hb (hbε.trans e2) (heat_lead h₁ h₂) hre (hZ.mono hsub)
    fun t ht ↦ by
      have h2 := hZ0 t (hsub ht)
      have h3 : Complex.exp (k * Z t) * lead k g₁ g₂ t (Z t) = 0 := by
        rw [← h2, lead, mul_add, ← mul_assoc, ← Complex.exp_add]
        congr 3; ring_nf
      exact (mul_eq_zero.mp h3).resolve_left (Complex.exp_ne_zero _)
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [← Complex.ofReal_mul, hkτ, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at h2
  have h3 := (abs_le.mp h2).1
  have h4 := (abs_le.mp (hX (t₀ - τ) (hsub ⟨le_rfl, by linarith⟩))).2
  have h5 := (abs_le.mp (hX t₀ ht₀')).1
  have h6 : 0 < η * d := by positivity
  have h7 : 2 * r = η * d / 256 := by rw [hrd]; ring
  linarith

/-- The estimate for the real part on the shorter interval. -/
theorem exists_real_step {k₀ k₁ η : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hηk : 5 * η ≤ k₀) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k d T b : ℝ) (n : ℕ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ → 1 ≤ d → 1 ≤ n →
      n * log (2 + d) ≤ ε * d → 0 ≤ b → b ≤ ε →
      Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₁ t) (Z T) d n b) →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₂ t) (Z T) d n b) →
      ContinuousOn Z (Icc (T - 3 * d) T) →
      (∀ t ∈ Icc (T - 3 * d) T,
        Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * d) T, |(Z t).re - (Z T).re| ≤ 2 * η * d) →
      (∀ t ∈ Icc (T - 3 * d) T, |(Z t).im - (Z T).im| ≤ η * d) →
      ∀ t ∈ Icc (T - 2 * d) T, |(Z t).re - (Z T).re| ≤ η / 2 * d := by
  obtain ⟨ε, hε, hε1, h⟩ := exists_right_bound hk₀ hk₁ hη hη1 hηk
  refine ⟨ε, hε, hε1, fun g₁ g₂ k d T b n Z hk hk' hd hn hnd hb hbε h₁ h₂ hr₁ hr₂ hZ hZ0 hX hY
    t ht ↦ ?_⟩
  have hT : T ∈ Icc (T - 2 * d) T := ⟨by linarith, le_rfl⟩
  have a1 := h g₁ g₂ k d T b n Z hk hk' hd hn hnd hb hbε h₁ h₂ hr₁ hr₂ hZ hZ0 hX hY
  have a2 := h (refl g₂) (refl g₁) k d T b n (fun t ↦ -Z t) hk hk' hd hn hnd hb hbε
    (by have := h₂.reflect; rwa [neg_neg] at this) h₁.reflect
    (fun t ht ↦ (hr₂ t ht).reflect) (fun t ht ↦ (hr₁ t ht).reflect) hZ.neg
    (fun t ht ↦ by
      have := hZ0 t ht
      simp only [refl, neg_neg]
      rw [← this, add_comm]
      congr 3 <;> ring)
    (fun t ht ↦ by
      rw [Complex.neg_re, Complex.neg_re, neg_sub_neg, abs_sub_comm]; exact hX t ht)
    (fun t ht ↦ by
      rw [Complex.neg_im, Complex.neg_im, neg_sub_neg, abs_sub_comm]; exact hY t ht)
  have b1 := a1 t ht
  have b2 := a1 T hT
  have b3 := a2 t ht
  have b4 := a2 T hT
  rw [edge_reflect, Complex.neg_re] at b3 b4
  have h6 : 0 < η * d := by positivity
  rw [abs_le]
  constructor <;> linarith

end MMSE.Bounded
