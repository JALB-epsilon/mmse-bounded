import Bounded.RealStep
import Bounded.OppositeScale
import Bounded.Speed

/-! One step of the descent in time. If few zeros of the two factors are near, and the real part
of the zero is controlled on the longer interval, then both coordinates move little. -/

noncomputable section
open Set Metric Real

namespace MMSE.Bounded

/-- A function without zeros in a disc. -/
theorem Represented.no_zeros {G : ℂ → ℂ} {c z : ℂ} {ρ b : ℝ} (h : Represented G c ρ 0 b)
    (hz : closedBall z 1 ⊆ ball c ρ) :
    G z ≠ 0 ∧ ‖logDeriv G z‖ ≤ b ∧ ‖deriv (logDeriv G) z‖ ≤ b := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  obtain rfl : n = 0 := Nat.le_zero.mp hn
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at heq
  have hz' : z ∈ ball c ρ := hz (mem_closedBall_self zero_le_one)
  have he {w : ℂ} (hw : w ∈ ball c ρ) : G =ᶠ[nhds w] k :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) heq
  have hl {w : ℂ} (hw : w ∈ ball c ρ) : logDeriv G w = logDeriv k w := by
    rw [logDeriv_apply, logDeriv_apply, (he hw).deriv_eq, (he hw).eq_of_nhds]
  refine ⟨by rw [heq z hz']; exact h0 z hz', by rw [hl hz']; exact hk z hz', ?_⟩
  have hl' : logDeriv G =ᶠ[nhds z] logDeriv k :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz') fun w hw ↦ hl hw
  have hld : DifferentiableOn ℂ (logDeriv k) (closedBall z 1) := fun w hw ↦ by
    have hwU := isOpen_ball.mem_nhds (hz hw)
    exact (((hd.deriv isOpen_ball).differentiableAt hwU).div (hd.differentiableAt hwU)
      (h0 w (hz hw))).differentiableWithinAt
  rw [hl'.deriv_eq]
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (hld.diffContOnCl_ball subset_rfl) fun w hw ↦ hk w (hz (sphere_subset_closedBall hw))
  rwa [div_one] at this

/-- The case without nearby zeros. -/
theorem quiet_step {k₀ η : ℝ} (hk₀ : 0 < k₀) (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k d T b : ℝ) (Z : ℝ → ℂ), k₀ ≤ k → 1 ≤ d → 0 ≤ b → b ≤ ε →
      Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₁ t) (Z T) (3 * d) 0 b) →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₂ t) (Z T) (3 * d) 0 b) →
      ContinuousOn Z (Icc (T - 3 * d) T) →
      (∀ t ∈ Icc (T - 3 * d) T, pair k g₁ g₂ t (Z t) = 0) →
      ∀ t ∈ Icc (T - 3 * d) T, ‖Z t - Z T‖ ≤ η * d := by
  refine ⟨min (k₀ / 4) (η / (3 * (1 + 1 / k₀))), by positivity,
    fun g₁ g₂ k d T b Z hk hd hb hbε h₁ h₂ hr₁ hr₂ hZ hZ0 ↦ ?_⟩
  have hd0 : 0 < d := by linarith
  have hk0 : 0 < k := by linarith
  have e1 : b ≤ k₀ / 4 := hbε.trans (min_le_left _ _)
  have e2 : (1 + 1 / k) * b * 3 ≤ η := by
    have h1 : b ≤ η / (3 * (1 + 1 / k₀)) := hbε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 1 / k ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ hk
    nlinarith
  have hstep (t : ℝ) (ht : t ∈ Icc (T - 3 * d) T)
      (hin : ∀ s ∈ Icc t T, Z s ∈ closedBall (Z T) d) : ‖Z t - Z T‖ ≤ η * d := by
    have hsub : Icc t T ⊆ Icc (T - 3 * d) T := Icc_subset_Icc_left ht.1
    have hb' (s : ℝ) (hs : s ∈ Icc t T) : closedBall (Z s) 1 ⊆ ball (Z T) (3 * d) :=
      (closedBall_subset_closedBall' (by linarith [mem_closedBall.mp (hin s hs)])).trans
        (closedBall_subset_ball (by linarith : 1 + d < 3 * d))
    have h1 := pair_displacement (K := 1) (P := fun s ↦ b * s) (E := fun _ ↦ b) hk0 h₁ h₂ ht.2
      (hZ.mono hsub) (fun s hs ↦ hZ0 s (hsub hs)) (by fun_prop)
      (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul b) (fun s _ ↦ by linarith)
      (fun s hs ↦ by
        rw [one_mul]; exact (hr₁ s (hsub hs)).no_zeros (hb' s hs))
      (fun s hs ↦ by
        rw [one_mul]; exact (hr₂ s (hsub hs)).no_zeros (hb' s hs))
    refine h1.trans ?_
    calc (1 + 1 / k) * (b * T - b * t) = (1 + 1 / k) * b * (T - t) := by ring
      _ ≤ (1 + 1 / k) * b * (3 * d) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
      _ = (1 + 1 / k) * b * 3 * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 hd0.le
  have hconf := confined_back (c := Z T) (ρ := d) hZ (by simp [hd0.le]) fun t ht hin ↦ by
    have := hstep t ht hin
    nlinarith
  exact fun t ht ↦ hstep t ht fun s hs ↦ hconf s ⟨ht.1.trans hs.1, hs.2⟩

/-- The estimate for the imaginary part. -/
theorem exists_im_step {k₀ k₁ η R : ℝ} (hk₀ : 0 < k₀) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hR : 1 ≤ R) (hRk : 6 * k₁ ≤ R) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k d T b : ℝ) (n : ℕ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ → 1 ≤ d → 1 ≤ n →
      n * log (2 + d) ≤ ε * d → 0 ≤ b → b ≤ ε →
      Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₁ t) (Z T) (4 * R * d) n b) →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₂ t) (Z T) (4 * R * d) n b) →
      (∀ t ∈ Icc (T - 3 * d) T, ∃ z ∈ ball (Z T) d, pair k g₁ g₂ t z ≠ 0) →
      ContinuousOn Z (Icc (T - 3 * d) T) →
      (∀ t ∈ Icc (T - 3 * d) T, pair k g₁ g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * d) T, |(Z t).re - (Z T).re| ≤ 2 * η * d) →
      ∀ t ∈ Icc (T - 3 * d) T, |(Z t).im - (Z T).im| ≤ η * d := by
  obtain ⟨C, hC, hopp⟩ := exists_opposite hk₀
  set η' := min (1 / (2 * C)) (min (η / (12 * C)) (η / (4 * R))) with hη'
  have a1 : η' ≤ 1 / (2 * C) := min_le_left _ _
  have a2 : η' ≤ η / (12 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : η' ≤ η / (4 * R) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C', hC', hnum⟩ := small_numeric (K := 1) (A := C) (η := η') le_rfl hC (by positivity)
  have hlR : 0 ≤ log R := log_nonneg hR
  refine ⟨min (1 / (2 * C)) (min (η / (12 * C)) (1 / (C' * (log R + 1)))), by positivity,
    fun g₁ g₂ k d T b n Z hk hk' hd hn hnd hb hbε h₁ h₂ hr₁ hr₂ hne hZ hZ0 hX ↦ ?_⟩
  set ε := min (1 / (2 * C)) (min (η / (12 * C)) (1 / (C' * (log R + 1)))) with hε
  have b1 : b ≤ 1 / (2 * C) := hbε.trans (min_le_left _ _)
  have b2 : b ≤ η / (12 * C) := hbε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : ε ≤ 1 / (C' * (log R + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at a1 a2 a3 b1 b2 b3
  have hd0 : 0 < d := by linarith
  have hk0 : 0 < k := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := one_le_log_two_add hd
  have hr1 : 1 ≤ R * d := one_le_mul_of_one_le_of_one_le hR hd
  have hrd : d ≤ R * d := le_mul_of_one_le_left hd0.le hR
  have hs : C' * (n * log (2 + R * d)) ≤ R * d := by
    have h1 : log (2 + R * d) ≤ (log R + 1) * log (2 + d) := by
      calc log (2 + R * d) ≤ log (R * (2 + d)) := log_le_log (by positivity) (by linarith)
        _ = log R + log (2 + d) := log_mul (by positivity) (by positivity)
        _ ≤ _ := by nlinarith
    calc _ ≤ C' * (n * ((log R + 1) * log (2 + d))) := by gcongr
      _ = C' * (log R + 1) * (n * log (2 + d)) := by ring
      _ ≤ C' * (log R + 1) * (ε * d) := mul_le_mul_of_nonneg_left hnd (by positivity)
      _ = ε * (C' * (log R + 1)) * d := by ring
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right b3 hd0.le
      _ ≤ _ := by linarith
  obtain ⟨α, hα, hα1, hα2⟩ := hnum (R * d) n 0 n hr1 hn1 hs (by linarith) le_rfl
    (by positivity)
  rw [add_zero] at hα1
  have hstep (t : ℝ) (ht : t ∈ Icc (T - 3 * d) T)
      (hin : ∀ s ∈ Icc t T, Z s ∈ closedBall (Z T) (d / 2)) :
      |(Z t).im - (Z T).im| ≤ η * d := by
    have hsub : Icc t T ⊆ Icc (T - 3 * d) T := Icc_subset_Icc_left ht.1
    have hTt : T - t ≤ 3 * d := by linarith [ht.1]
    have hkT : k * (T - t) ≤ R * d / 2 := by
      calc k * (T - t) ≤ k₁ * (3 * d) := mul_le_mul hk' hTt (by linarith [ht.2]) (by linarith)
        _ ≤ _ := by nlinarith
    have hsh {σ : ℂ} (hσ : ‖σ‖ = k) {s : ℝ} (hs : s ∈ Icc t T) :
        3 * (R * d) + ‖σ * (s - t)‖ ≤ 4 * R * d := by
      rw [norm_mul, hσ, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hs.1])]
      have : k * (s - t) ≤ k * (T - t) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hk0.le
      linarith
    have hk1 : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h1 := hopp g₁ g₂ univ (Z T) k (R * d) t T b α n Z hk hr1 hα hb ht.2 hkT
      (by nlinarith) isOpen_univ (fun _ _ ↦ trivial) (h₁.mono subset_rfl (subset_univ _))
      (h₂.mono subset_rfl (subset_univ _))
      (fun s hs ↦ (hr₁ s (hsub hs)).translate (hsh hk1 hs))
      (fun s hs ↦ (hr₂ s (hsub hs)).translate (hsh (by rw [norm_neg, hk1]) hs))
      (fun s hs ↦ by
        obtain ⟨z, hz, hz'⟩ := hne s (hsub hs)
        exact ⟨z, ball_subset_ball (by linarith) hz, hz'⟩) (hZ.mono hsub)
      (fun s hs ↦ closedBall_subset_closedBall (by linarith) (hin s hs))
      fun s hs ↦ hZ0 s (hsub hs)
    rw [Complex.sub_im] at h1
    refine h1.trans ?_
    have h2 : C * ((1 / α + b + n / (R * d)) * (T - t)) ≤ η / 2 * d := by
      calc _ ≤ C * ((η' + b) * (3 * d)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hTt
              (by linarith [ht.2]) (by positivity)) hC.le
        _ = (η' * (12 * C) + b * (12 * C)) / 4 * d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd0.le
    have h3 : η' * (R * d) ≤ η / 4 * d := by
      calc _ = η' * (4 * R) / 4 * d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd0.le
    have h4 : 0 < η * d := by positivity
    rw [mul_add]
    linarith
  have hconf := confined_back (c := Z T) (ρ := d / 2) hZ
    (by rw [sub_self, norm_zero]; positivity) fun t ht hin ↦ by
    have h1 := hstep t ht hin
    have h2 := hX t ht
    have h3 := Complex.norm_le_abs_re_add_abs_im (Z t - Z T)
    rw [Complex.sub_re, Complex.sub_im] at h3
    have h4 : 3 * η * d < d / 2 := by nlinarith
    linarith
  exact fun t ht ↦ hstep t ht fun s hs ↦ hconf s ⟨ht.1.trans hs.1, hs.2⟩

/-- One step of the descent. -/
theorem exists_sparse_step {k₀ k₁ η R : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hηk : 5 * η ≤ k₀) (hR : 1 ≤ R) (hRk : 6 * k₁ ≤ R) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k d T b : ℝ) (n : ℕ) (Z : ℝ → ℂ), k₀ ≤ k → k ≤ k₁ → 1 ≤ d →
      n * log (2 + d) ≤ ε * d → 0 ≤ b → b ≤ ε →
      Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₁ t) (Z T) (4 * R * d) n b) →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₂ t) (Z T) (4 * R * d) n b) →
      (∀ t ∈ Icc (T - 3 * d) T, ∃ z ∈ ball (Z T) d, pair k g₁ g₂ t z ≠ 0) →
      ContinuousOn Z (Icc (T - 3 * d) T) →
      (∀ t ∈ Icc (T - 3 * d) T, pair k g₁ g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * d) T, |(Z t).re - (Z T).re| ≤ 2 * η * d) →
      (∀ t ∈ Icc (T - 2 * d) T, |(Z t).re - (Z T).re| ≤ η / 2 * d) ∧
        ∀ t ∈ Icc (T - 3 * d) T, |(Z t).im - (Z T).im| ≤ η * d := by
  obtain ⟨ε₁, hε₁, h1⟩ := quiet_step (η := η / 2) hk₀ (by positivity) (by linarith)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_im_step (k₁ := k₁) hk₀ hη hη1 hR hRk
  obtain ⟨ε₃, hε₃, -, h3⟩ := exists_real_step hk₀ hk₁ hη hη1 hηk
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity,
    fun g₁ g₂ k d T b n Z hk hk' hd hnd hb hbε h₁ h₂ hr₁ hr₂ hne hZ hZ0 hX ↦ ?_⟩
  have hd0 : 0 < d := by linarith
  have e2 : min ε₁ (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : min ε₁ (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hdR : d ≤ R * d := le_mul_of_one_le_left hd0.le hR
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := h1 g₁ g₂ k d T b Z hk hd hb (hbε.trans (min_le_left _ _)) h₁ h₂
      (fun t ht ↦ (hr₁ t ht).mono (by linarith) le_rfl le_rfl)
      (fun t ht ↦ (hr₂ t ht).mono (by linarith) le_rfl le_rfl) hZ hZ0
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (h t ⟨by linarith [ht.1], ht.2⟩)
    · rw [← Complex.sub_im]
      refine (Complex.abs_im_le_norm _).trans ((h t ht).trans ?_)
      nlinarith
  · have hY := h2 g₁ g₂ k d T b n Z hk hk' hd hn
      (hnd.trans (mul_le_mul_of_nonneg_right e2 hd0.le)) hb (hbε.trans e2) h₁ h₂ hr₁ hr₂ hne hZ
      hZ0 hX
    exact ⟨h3 g₁ g₂ k d T b n Z hk hk' hd hn
      (hnd.trans (mul_le_mul_of_nonneg_right e3 hd0.le)) hb (hbε.trans e3) h₁ h₂
      (fun t ht ↦ (hr₁ t ht).mono (by linarith) le_rfl le_rfl)
      (fun t ht ↦ (hr₂ t ht).mono (by linarith) le_rfl le_rfl) hZ hZ0 hX hY, hY⟩

end MMSE.Bounded
