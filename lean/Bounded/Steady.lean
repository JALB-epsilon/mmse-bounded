import Bounded.Circles
import Motion.Comparison
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The maximum of a heat solution on a fixed disc changes slowly in time, when the solution
has few zeros near the disc. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

/-- The largest value of `|G|` on a closed disc. -/
def peak (G : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : ℝ := sSup ((fun z ↦ ‖G z‖) '' closedBall c ρ)

variable {G : ℂ → ℂ} {c : ℂ} {ρ b Λ : ℝ} {N : ℕ}

theorem le_peak (hG : ContinuousOn G (closedBall c ρ)) {z : ℂ} (hz : z ∈ closedBall c ρ) :
    ‖G z‖ ≤ peak G c ρ :=
  ((isCompact_closedBall c ρ).image_of_continuousOn hG.norm).isLUB_sSup
    ((nonempty_of_mem hz).image _) |>.1 (mem_image_of_mem _ hz)

theorem peak_attained (hG : ContinuousOn G (closedBall c ρ)) (hρ : 0 ≤ ρ) :
    ∃ z ∈ closedBall c ρ, peak G c ρ = ‖G z‖ :=
  (isCompact_closedBall c ρ).exists_sSup_image_eq (nonempty_closedBall.mpr hρ) hG.norm

/-- Values in the larger disc. -/
theorem Represented.le_peak (hG : Represented G c (3 * ρ) N b) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hd : Continuous G) (hΛ : N * log 36 + 4 * ρ * b ≤ Λ) :
    0 < peak G c ρ ∧ ∀ z ∈ closedBall c (2 * ρ), ‖G z‖ ≤ peak G c ρ * exp Λ := by
  obtain ⟨w, hw, hw0, h⟩ := hG.max_ratio hb hρ hρ le_rfl (w₀ := c)
    (closedBall_subset_closedBall (by linarith))
  have h1 := MMSE.Bounded.le_peak hd.continuousOn hw
  refine ⟨(norm_pos_iff.mpr hw0).trans_le h1, fun z hz ↦ (h z hz).trans ?_⟩
  rw [mul_comm]
  refine mul_le_mul h1 (exp_le_exp.mpr ?_) (exp_pos _).le ((norm_nonneg _).trans h1)
  rwa [mul_div_assoc, div_self hρ.ne', mul_one]

/-- The logarithm of the modulus along a differentiable path. -/
theorem hasDerivAt_log_norm {F : ℝ → ℂ} {F' : ℂ} {t L : ℝ} (hF : HasDerivAt F F' t)
    (h0 : F t ≠ 0) (hL : ‖F'‖ ≤ L * ‖F t‖) :
    ∃ v, HasDerivAt (fun s ↦ log ‖F s‖) v t ∧ |v| ≤ L := by
  have hn : 0 < ‖F t‖ := norm_pos_iff.mpr h0
  have h1 := (hF.norm_sq.log (by positivity)).const_mul (1 / 2)
  have h2 : (fun s ↦ 1 / 2 * log (‖F s‖ ^ 2)) = fun s ↦ log ‖F s‖ := by
    funext s; rw [log_pow]; push_cast; ring
  rw [h2] at h1
  refine ⟨_, h1, ?_⟩
  have h3 := abs_real_inner_le_norm (F t) F'
  rw [show 1 / 2 * (2 * inner ℝ (F t) F' / ‖F t‖ ^ 2) = inner ℝ (F t) F' / ‖F t‖ ^ 2 by ring,
    abs_div, abs_of_pos (show 0 < ‖F t‖ ^ 2 by positivity), div_le_iff₀ (by positivity)]
  nlinarith

theorem continuous_peak {g : ℂ → ℂ → ℂ} (hg : Continuous fun q : ℂ × ℂ ↦ g q.1 q.2) :
    Continuous fun t : ℝ ↦ peak (g t) c ρ := by
  apply (isCompact_closedBall c ρ).continuous_sSup (f := fun (t : ℝ) z ↦ ‖g t z‖)
  exact (hg.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)).norm

/-- The maximum changes at a rate at most proportional to the number of zeros. -/
theorem Heat.peak_steady {g : ℂ → ℂ → ℂ} {a : ℂ} (hg : Heat g a 0 univ univ) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hΛ1 : 1 ≤ Λ) (hΛ : N * log 36 + 4 * ρ * b ≤ Λ) {t₀ t₁ : ℝ} (hab : t₀ ≤ t₁)
    (hrep : ∀ t ∈ Icc t₀ t₁, Represented (g t) c (3 * ρ) N b) :
    |log (peak (g t₁) c ρ) - log (peak (g t₀) c ρ)| ≤
      (8 * (Λ / ρ) ^ 2 + 8 * ‖a‖ * (Λ / ρ)) * (t₁ - t₀) := by
  have hcont : Continuous fun q : ℂ × ℂ ↦ g q.1 q.2 := by
    have := hg.joint.cont
    rwa [univ_prod_univ, continuousOn_univ] at this
  have hsp (t : ℂ) : Differentiable ℂ (g t) := fun z ↦
    (hg.joint.space t (mem_univ _)).differentiableAt univ_mem
  have hpos (t : ℝ) (ht : t ∈ Icc t₀ t₁) := (hrep t ht).le_peak hb hρ (hsp t).continuous hΛ
  set f : ℝ → ℝ := fun t ↦ log (peak (g t) c ρ) with hf
  set L := 8 * (Λ / ρ) ^ 2 + 8 * ‖a‖ * (Λ / ρ) with hL
  have hfc : ContinuousOn f (Icc t₀ t₁) :=
    (continuous_peak hcont).continuousOn.log fun t ht ↦ (hpos t ht).1.ne'
  -- a lower function at each time
  have htouch (t : ℝ) (ht : t ∈ Ioo t₀ t₁) : ∃ (F : ℝ → ℝ) (v : ℝ), HasDerivAt F v t ∧ |v| ≤ L ∧
      f t = F t ∧ ∀ᶠ s in 𝓝 t, F s ≤ f s := by
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨h0, h2⟩ := hpos t htI
    obtain ⟨w, hw, hpw⟩ := peak_attained (hsp t).continuous.continuousOn hρ.le (c := c)
    have hw0 : g t w ≠ 0 := by rw [← norm_pos_iff, ← hpw]; exact h0
    obtain ⟨h3, h4⟩ := deriv_le_of_max hρ hΛ1 (hsp t).differentiableOn hw
      (fun z hz ↦ (le_peak (hsp t).continuous.continuousOn hz).trans hpw.le)
      fun z hz ↦ (h2 z hz).trans_eq (by rw [hpw])
    have h5 : HasDerivAt (fun s : ℝ ↦ g s w)
        (deriv (deriv (g t)) w / 2 + a * deriv (g t) w + 0 * g t w) t := by
      rw [← hg.eq t (mem_univ _) w (mem_univ _)]
      exact ((hg.joint.time w (mem_univ _)).differentiableAt univ_mem).hasDerivAt.comp_ofReal
    obtain ⟨v, hv, hvL⟩ := hasDerivAt_log_norm (L := L) h5 hw0 (by
      rw [zero_mul, add_zero]
      calc _ ≤ ‖deriv (deriv (g t)) w‖ / 2 + ‖a‖ * ‖deriv (g t) w‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_div, norm_mul]; norm_num
        _ ≤ 16 * (Λ / ρ) ^ 2 * ‖g t w‖ / 2 + ‖a‖ * (8 * Λ / ρ * ‖g t w‖) := by gcongr
        _ = _ := by rw [hL]; ring)
    refine ⟨_, v, hv, hvL, by simp only [hf]; rw [hpw], ?_⟩
    have h6 : ∀ᶠ s : ℝ in 𝓝 t, g s w ≠ 0 := h5.continuousAt.eventually_ne hw0
    filter_upwards [h6] with s hs
    exact log_le_log (norm_pos_iff.mpr hs) (le_peak (hsp s).continuous.continuousOn hw)
  have h1 : f t₀ - f t₁ ≤ L * (t₁ - t₀) := compare_open hab hfc fun t ht ↦ by
    obtain ⟨F, v, h2, h3, h4, h5⟩ := htouch t ht
    exact ⟨F, v, h2, (abs_le.mp h3).1, h4, h5⟩
  have h2 : f t₁ - f t₀ ≤ L * (t₁ - t₀) := by
    have h3 := compare_open (f := fun s ↦ f (-s)) (c := L) (neg_le_neg hab)
      (hfc.comp continuousOn_neg fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      fun t ht ↦ by
        obtain ⟨F, v, h2, h3, h4, h5⟩ := htouch (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ⟨fun s ↦ F (-s), -v, ?_, by linarith [(abs_le.mp h3).2], h4, ?_⟩
        · simpa using h2.comp t (hasDerivAt_neg t)
        · exact (continuous_neg.tendsto t).eventually h5
    simp only [neg_neg] at h3
    linarith
  rw [abs_le]
  constructor <;> linarith

end MMSE.Bounded
