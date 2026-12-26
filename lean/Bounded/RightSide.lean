import Bounded.Steady
import Bounded.Dominated
import Bounded.Follow
import Bounded.Half

/-! To the right of the line where the two factors have equal size, the sum has as few zeros
as the first factor. The line does not depend on time, up to a small part of the scale. -/

noncomputable section
open Set Metric Real

namespace MMSE.Bounded

theorem Represented.sub_ball {G : ℂ → ℂ} {c c' : ℂ} {ρ ρ' b : ℝ} {N : ℕ}
    (h : Represented G c ρ N b) (hs : ball c' ρ' ⊆ ball c ρ) : Represented G c' ρ' N b := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  exact ⟨n, p, k, hn, hd.mono hs, fun z hz ↦ heq z (hs hz), fun z hz ↦ h0 z (hs hz),
    fun z hz ↦ hk z (hs hz)⟩

/-- The sum of the two factors, divided by the exponential of the first. -/
def lead (k : ℝ) (g₁ g₂ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  g₁ t z + Complex.exp (-2 * k * z) * g₂ t z

theorem heat_lead {k : ℝ} {g₁ g₂ : ℂ → ℂ → ℂ} (h₁ : Heat g₁ k 0 univ univ)
    (h₂ : Heat g₂ (-k) 0 univ univ) : Heat (lead k g₁ g₂) k 0 univ univ := by
  refine h₁.add ?_ isOpen_univ isOpen_univ
  have := h₂.twist_drift (κ := -2 * k)
  convert this using 1 <;> ring

/-- Position of the line on which the two factors have equal size. -/
def edge (k : ℝ) (g₁ g₂ : ℂ → ℂ → ℂ) (c : ℂ) (ρ T : ℝ) : ℝ :=
  (log (peak (g₂ T) c ρ) - log (peak (g₁ T) c ρ)) / (2 * k)

theorem log_36 : log 36 ≤ 4 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h2 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [h2]
  calc (36 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 4

/-- The maximum of a factor on the disc, during an interval comparable to the scale. -/
theorem peak_change {g : ℂ → ℂ → ℂ} {a c : ℂ} {k₁ d T b ε : ℝ} {n : ℕ} (hd : 0 < d)
    (hε1 : ε ≤ 1) (hn : 1 ≤ n) (hnd : n ≤ ε * d) (hb : 0 ≤ b) (hbε : b ≤ ε)
    (ha : ‖a‖ ≤ k₁) (hg : Heat g a 0 univ univ)
    (hrep : ∀ t ∈ Icc (T - 3 * d) T, Represented (g t) c d n b) {t : ℝ}
    (ht : t ∈ Icc (T - 3 * d) T) :
    0 < peak (g t) c (d / 4) ∧
    (∀ z ∈ closedBall c (d / 2), ‖g t z‖ ≤ peak (g t) c (d / 4) * exp (5 * (ε * d))) ∧
    |log (peak (g T) c (d / 4)) - log (peak (g t) c (d / 4))| ≤
      (9600 + 480 * k₁) * (ε * d) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : 0 < ε := by
    by_contra! hcon
    nlinarith
  have hsub {u : ℝ} (hu : u ∈ Icc (T - 3 * d) T) :
      Represented (g u) c (3 * (d / 4)) n b := (hrep u hu).mono (by linarith) le_rfl le_rfl
  have hΛ : n * log 36 + 4 * (d / 4) * b ≤ 5 * (ε * d) := by
    have h1 : n * log 36 ≤ n * 4 := mul_le_mul_of_nonneg_left log_36 (by positivity)
    have h2 : d * b ≤ d * ε := mul_le_mul_of_nonneg_left hbε hd.le
    linarith
  have hcont : Continuous (g t) := by
    have : Differentiable ℂ (g t) := fun z ↦
      (hg.joint.space t (mem_univ _)).differentiableAt Filter.univ_mem
    exact this.continuous
  obtain ⟨h1, h2⟩ := (hsub ht).le_peak hb (by positivity) hcont hΛ
  refine ⟨h1, fun z hz ↦ h2 z (by rwa [show 2 * (d / 4) = d / 2 by ring]), ?_⟩
  have h3 := hg.peak_steady (c := c) (ρ := d / 4) (by positivity) hb
    (by linarith : (1 : ℝ) ≤ 5 * (ε * d)) hΛ ht.2 fun u hu ↦
      hsub ⟨ht.1.trans hu.1, hu.2⟩
  refine h3.trans ?_
  have h4 : 5 * (ε * d) / (d / 4) = 20 * ε := by field_simp; norm_num
  rw [h4]
  have h5 : 8 * (20 * ε) ^ 2 + 8 * ‖a‖ * (20 * ε) ≤ (3200 + 160 * k₁) * ε := by nlinarith
  calc _ ≤ (3200 + 160 * k₁) * ε * (3 * d) := by
        have hk₁ : 0 ≤ k₁ := (norm_nonneg a).trans ha
        exact mul_le_mul h5 (by linarith [ht.1]) (by linarith [ht.2]) (by positivity)
    _ = _ := by ring

theorem exists_right_rep {k₀ k₁ θ : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k₁) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1 / 2) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k d T b : ℝ) (n : ℕ) (c : ℂ), k₀ ≤ k → k ≤ k₁ → 0 < d → 1 ≤ n →
      n ≤ ε * d → 0 ≤ b → b ≤ ε → Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₁ t) c d n b) →
      (∀ t ∈ Icc (T - 3 * d) T, Represented (g₂ t) c d n b) →
      ∀ t ∈ Icc (T - 3 * d) T, ∀ w, ‖w - c‖ ≤ d / 4 →
        edge k g₁ g₂ c (d / 4) T + 3 / 2 * θ * d ≤ w.re →
        Represented (lead k g₁ g₂ t) w (6 * (θ * d / 64)) (80 * n)
          (192 * n / (θ * d / 64) + b) := by
  set C₁ := 9600 + 480 * k₁ with hC₁
  set ℓ := log (576 / θ) with hℓ
  have hk₁0 : 0 < k₁ := by linarith
  have hC₁0 : 0 < C₁ := by positivity
  have hℓ0 : 0 ≤ ℓ := log_nonneg (by rw [one_le_div hθ]; linarith)
  refine ⟨min 1 (2 * k₀ * θ / (2 * C₁ + 15 + ℓ)), by positivity, min_le_left _ _,
    fun g₁ g₂ k d T b n c hk hk' hd hn hnd hb hbε h₁ h₂ hr₁ hr₂ t ht w hw hwre ↦ ?_⟩
  set ε := min 1 (2 * k₀ * θ / (2 * C₁ + 15 + ℓ)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (2 * C₁ + 15 + ℓ) ≤ 2 * k₀ * θ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hk0 : 0 < k := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTT : T ∈ Icc (T - 3 * d) T := ⟨by linarith, le_rfl⟩
  have hkn : ‖(k : ℂ)‖ ≤ k₁ := by rwa [Complex.norm_real, Real.norm_of_nonneg hk0.le]
  obtain ⟨p1, u1, s1⟩ := peak_change hd hε1 hn hnd hb hbε hkn h₁ hr₁ ht
  obtain ⟨p2, u2, s2⟩ := peak_change (k₁ := k₁) hd hε1 hn hnd hb hbε (by rwa [norm_neg]) h₂ hr₂ ht
  set r := θ * d / 64 with hr
  have hr0 : 0 < r := by positivity
  have h32 : 32 * r = θ * d / 2 := by rw [hr]; ring
  have hθd : θ * d ≤ d / 2 := by nlinarith
  have hball : ball w (32 * r) ⊆ ball c d := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by congr 1; ring
      _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
      _ < d := by linarith
  have hball' : ball w (32 * r) ⊆ closedBall c (d / 2) := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz
    rw [mem_closedBall_iff_norm]
    calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by congr 1; ring
      _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  -- a point where the first factor is large
  have hrep' : Represented (g₁ t) c (3 * (d / 4)) n b :=
    (hr₁ t ht).mono (by linarith) le_rfl le_rfl
  obtain ⟨w', hw', -, hmax⟩ := hrep'.max_ratio hb (by positivity) hr0
    (by rw [hr]; linarith) (w₀ := w) (by
      rw [show 2 * (d / 4) = d / 2 by ring]
      exact (closedBall_subset_ball (by linarith)).trans hball')
  have h36 : 36 * (d / 4) / r = 576 / θ := by rw [hr]; field_simp; norm_num
  have hcont : Continuous (g₁ t) := by
    have : Differentiable ℂ (g₁ t) := fun z ↦
      (h₁.joint.space t (mem_univ _)).differentiableAt Filter.univ_mem
    exact this.continuous
  have hm : peak (g₁ t) c (d / 4) * exp (-((ℓ + 1) * (ε * d))) ≤ ‖g₁ t w'‖ := by
    obtain ⟨v, hv, hpv⟩ := peak_attained hcont.continuousOn (c := c) (ρ := d / 4) (by positivity)
    have h1 := hmax v (closedBall_subset_closedBall (by linarith) hv)
    rw [h36, ← hpv] at h1
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
    refine h1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _))
    have h2 : n * ℓ ≤ ε * d * ℓ := mul_le_mul_of_nonneg_right hnd hℓ0
    have h3 : d * b ≤ d * ε := mul_le_mul_of_nonneg_left hbε hd.le
    linarith
  have hdiff : DifferentiableOn ℂ (fun z ↦ Complex.exp (-2 * k * z) * g₂ t z)
      (ball w (32 * r)) :=
    ((h₂.twist_drift (κ := -2 * k)).joint.space t (mem_univ _)).mono (subset_univ _)
  refine Represented.add_small ((hr₁ t ht).sub_ball hball) hr0 hb hn hdiff
    (mul_pos p1 (exp_pos _)) (fun z hz ↦ ?_)
    ⟨w', closedBall_subset_ball (by linarith) hw', hm⟩
  -- the second factor is exponentially smaller
  have hzre : edge k g₁ g₂ c (d / 4) T + θ * d ≤ z.re := by
    have h1 : |(w - z).re| ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    linarith [le_abs_self (w.re - z.re), (mem_ball_iff_norm.mp hz).le]
  have hedge : 2 * k * edge k g₁ g₂ c (d / 4) T =
      log (peak (g₂ T) c (d / 4)) - log (peak (g₁ T) c (d / 4)) := by
    unfold edge; field_simp
  have hu2 := u2 z (hball' hz)
  have hre : (-2 * (k : ℂ) * z).re = -(2 * k * z.re) := by
    rw [show -2 * (k : ℂ) * z = ((-2 * k : ℝ) : ℂ) * z by push_cast; ring, Complex.re_ofReal_mul]
    ring
  rw [norm_mul, Complex.norm_exp, hre]
  have h7 : 7 * n + 64 * r * b + 1 ≤ 9 * (ε * d) := by
    have h1 : 64 * r * b ≤ 1 * (d * ε) := by
      rw [show 64 * r * b = θ * (d * b) by rw [hr]; ring]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hbε hd.le) (by positivity) one_pos.le
    linarith
  have hexp : -(2 * k * z.re) + log (peak (g₂ t) c (d / 4)) + 5 * (ε * d) +
      (7 * n + 64 * r * b + 1) ≤ log (peak (g₁ t) c (d / 4)) - (ℓ + 1) * (ε * d) := by
    have h1 : 2 * k * (edge k g₁ g₂ c (d / 4) T + θ * d) ≤ 2 * k * z.re :=
      mul_le_mul_of_nonneg_left hzre (by positivity)
    have h2 : 2 * k₀ * θ * d ≤ 2 * k * θ * d := by gcongr
    have h3 : ε * (2 * C₁ + 15 + ℓ) * d ≤ 2 * k₀ * θ * d :=
      mul_le_mul_of_nonneg_right hε2 hd.le
    linarith [(abs_le.mp s1).2, (abs_le.mp s1).1, (abs_le.mp s2).1, (abs_le.mp s2).2]
  calc _ ≤ exp (-(2 * k * z.re)) * (peak (g₂ t) c (d / 4) * exp (5 * (ε * d))) *
        exp (7 * n + 64 * r * b + 1) := by gcongr
    _ = exp (-(2 * k * z.re) + log (peak (g₂ t) c (d / 4)) + 5 * (ε * d) +
        (7 * n + 64 * r * b + 1)) := by
        rw [exp_add _ (7 * n + 64 * r * b + 1), exp_add _ (5 * (ε * d)),
          exp_add _ (log (peak (g₂ t) c (d / 4))), exp_log p2]; ring
    _ ≤ exp (log (peak (g₁ t) c (d / 4)) - (ℓ + 1) * (ε * d)) := exp_le_exp.mpr hexp
    _ = _ := by rw [sub_eq_add_neg, exp_add, exp_log p1]

end MMSE.Bounded
