import Bounded.Scene
import Bounded.Speed

/-! On a short interval without nearby zeros, the displacement is controlled by the growth of
the two lags. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

theorem weight_lipschitz {a : ℝ} (ha : 0 < a) (u v p : ℝ) :
    |weight a (u - p) - weight a (v - p)| ≤ 2 / a * |u - v| := by
  have h1 := weight_diff ha 0 (p - u) (p - v)
  rw [show (0 : ℝ) - (p - u) = u - p by ring, show (0 : ℝ) - (p - v) = v - p by ring,
    show p - u - (p - v) = -(u - v) by ring, abs_neg] at h1
  have hw (z : ℝ) : weight a z ≤ 2 := by
    unfold weight
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg z]
  have h2 := weight_pos ha (u - p)
  have h3 := weight_pos ha (v - p)
  refine h1.trans ?_
  calc |u - v| / (2 * a) * weight a (u - p) * weight a (v - p)
      ≤ |u - v| / (2 * a) * 2 * 2 := by gcongr <;> exact hw _
    _ = _ := by field_simp

/-- The load on a continuous path is continuous. -/
theorem ListContinuous.load {N : ℕ} {y : ℝ → Fin N → ℝ} {I : Set ℝ} {x : ℝ → ℝ} {a : ℝ}
    (h : ListContinuous y I) (ha : 0 < a) (hx : ContinuousOn x I) :
    ContinuousOn (fun t ↦ Motion.load a (y t) (x t)) I := by
  intro t ht
  have h1 := h (fun p ↦ weight a (x t - p))
    ((continuous_weight ha).comp (continuous_const.sub continuous_id)) t ht
  have h2 : Tendsto (fun s ↦ N * (2 / a * |x s - x t|)) (𝓝[I] t) (𝓝 0) := by
    have h3 : Tendsto (fun s ↦ N * (2 / a * |x s - x t|)) (𝓝[I] t)
        (𝓝 (N * (2 / a * |x t - x t|))) :=
      (((hx t ht).sub tendsto_const_nhds).abs.const_mul _).const_mul _
    simpa using h3
  have h4 : Tendsto (fun s ↦ Motion.load a (y s) (x s) - Motion.load a (y s) (x t))
      (𝓝[I] t) (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ ?_) h2
    unfold Motion.load
    rw [← Finset.sum_sub_distrib, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ weight_lipschitz ha _ _ _).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 := h4.add h1
  rw [zero_add] at h5
  refine h5.congr fun s ↦ ?_
  unfold Motion.load
  ring

/-- A primitive of a nonnegative continuous function on an interval. -/
theorem exists_primitive {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ f t) :
    ∃ P : ℝ → ℝ, Continuous P ∧ Monotone P ∧ ∀ t ∈ Icc a b, HasDerivAt P (f t) t := by
  let F : ℝ → ℝ := fun t ↦ f (projIcc a b hab t)
  have hF : Continuous F := hf.restrict.comp continuous_projIcc
  have hd (t : ℝ) : HasDerivAt (fun t ↦ ∫ s in a..t, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  refine ⟨_, continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt,
    monotone_of_hasDerivAt_nonneg hd fun t ↦ h0 _ (projIcc a b hab t).2, fun t ht ↦ ?_⟩
  have h1 : F t = f t := by simp only [F]; rw [projIcc_of_mem hab ht]
  rw [← h1]
  exact hd t

variable {N : ℕ} {k₀ k T R₁ B K J Φ α β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
  {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ : ℝ} {x : ℝ → ℝ} {Z : ℝ → ℂ}

theorem Scene.good (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) {τ d r s : ℝ}
    (hd : 0 ≤ d) (h0 : S₀ ≤ τ - d) (h1 : τ ≤ S₁) (hαr : α ≤ r)
    (hs0 : s < 4 * α * log (1 + r / α)) (hs1 : 6 * s ≤ r)
    (hsmall : B + 12 * K / α * (s / r) ≤ k₀ / 4)
    (hq₁ : ∀ t ∈ Icc (τ - d) τ, ∑ i, push α r ((Z τ).re + k * (t - T)) (y₁ t i) ≤ s)
    (hq₂ : ∀ t ∈ Icc (τ - d) τ, ∑ i, push α r ((Z τ).re + (-k) * (t - T)) (y₂ t i) ≤ s)
    (hx : Slow x (k₀ / 2)) (hxX : ∀ t ∈ Icc (τ - d) τ, x t + k * |t - T| ≤ X)
    (hxτ : ∀ t ∈ Icc (τ - d) τ, |x t - (Z τ).re| ≤ r / 8)
    (hZ : ContinuousOn Z (Icc (τ - d) τ)) (hZ0 : ∀ t ∈ Icc (τ - d) τ, pair k g₁ g₂ t (Z t) = 0)
    (hZτ : ∀ t ∈ Icc (τ - d) τ, |(Z t).re - (Z τ).re| ≤ r / 8)
    (hZR : ∀ t ∈ Icc (τ - d) τ, ‖Z t‖ + k * |t - T| ≤ R₁) :
    ∀ u ∈ Icc (τ - d) τ, ‖Z u - Z τ‖ ≤ (1 + (1 + 2 * K / α) / k₀) * (1 + 2 * K / (α * κ)) *
      (B * d + (height α R y₁ y₂ k T x τ - height α R y₁ y₂ k T x (τ - d))) := by
  have hab : τ - d ≤ τ := by linarith
  have hsub : Icc (τ - d) τ ⊆ Icc S₀ S₁ := Icc_subset_Icc h0 h1
  have hα := h.α_pos
  have hk := h.k_pos
  have hk₀ := h.k₀_pos
  have hκ := h.κ_pos
  have hK := h.K_pos
  have hB := h.B_nonneg
  have hr : 0 < r := by linarith
  -- the loads and their primitives
  have hcont {y : ℝ → Fin N → ℝ} (hy : ListContinuous y (Icc S₀ S₁)) (σ : ℝ) :
      ContinuousOn (fun t ↦ min 1 (load α (y t) (x t + σ * (t - T)))) (Icc (τ - d) τ) :=
    continuousOn_const.inf (ListContinuous.load (fun ψ hψ ↦ (hy ψ hψ).mono hsub) hα
      (hx.1.continuousOn.add (by fun_prop)))
  have hnn (y : ℝ → Fin N → ℝ) (σ t : ℝ) : 0 ≤ min 1 (load α (y t) (x t + σ * (t - T))) :=
    le_min zero_le_one (load_nonneg hα _ _)
  obtain ⟨P₁, c₁, m₁, d₁⟩ := exists_primitive hab (hcont h.swarm₁.cont k) fun t _ ↦ hnn y₁ k t
  obtain ⟨P₂, c₂, m₂, d₂⟩ := exists_primitive hab (hcont h.swarm₂.cont (-k)) fun t _ ↦ hnn y₂ (-k) t
  have e₁ := h.grow₁ (g := fun t ↦ κ * P₁ t) hab h0 h1 hx hxX (by fun_prop)
    (fun t ht ↦ (d₁ t (Ioo_subset_Icc_self ht)).const_mul κ) fun t _ ↦ le_rfl
  have e₂ := h.grow₂ (g := fun t ↦ κ * P₂ t) hab h0 h1 hx hxX (by fun_prop)
    (fun t ht ↦ (d₂ t (Ioo_subset_Icc_self ht)).const_mul κ) fun t _ ↦ le_rfl
  set W := height α R y₁ y₂ k T x τ - height α R y₁ y₂ k T x (τ - d) with hW
  have hsum : κ * ((P₁ τ - P₁ (τ - d)) + (P₂ τ - P₂ (τ - d))) ≤ W := by
    rw [hW]; unfold height; linarith
  -- the two factors at the path
  set E : ℝ → ℝ := fun t ↦ B + 2 * K / α * (min 1 (load α (y₁ t) (x t + k * (t - T))) +
    min 1 (load α (y₂ t) (x t + (-k) * (t - T)))) with hE
  have hKα : 0 ≤ 2 * K / α := by positivity
  have hfac {g : ℂ → ℂ → ℂ} {σ : ℝ} (hσ : |σ| = k) {y : Fin N → ℝ} {t : ℝ}
      (ht : t ∈ Icc (τ - d) τ) (hl : Listed (shift g σ T t) φ R₁ B y)
      (hq : ∑ i, push α r ((Z τ).re + σ * (t - T)) (y i) ≤ s) :
      (g t (Z t) ≠ 0 ∧ ‖logDeriv (g t) (Z t)‖ ≤
        B + 2 * K / α * min 1 (load α y (x t + σ * (t - T))) ∧
      ‖deriv (logDeriv (g t)) (Z t)‖ ≤ (1 + 2 * K / α) *
        (B + 2 * K / α * min 1 (load α y (x t + σ * (t - T))))) ∧
      min 1 (load α y (x t + σ * (t - T))) ≤ 3 / r * s := by
    have hv : |x t + σ * (t - T) - ((Z τ).re + σ * (t - T))| ≤ r / 8 := by
      rw [add_sub_add_right_eq_sub]; exact hxτ t ht
    refine ⟨hl.fine h.coord h.one_le_R₁ hB h.re hα hαr hq hs0 hs1 ?_ ?_ hv,
      (min_le_right _ _).trans (load_far hα hαr hq hs0 hv hv).2⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hσ]
      exact hZR t ht
    · rw [add_sub_add_right_eq_sub]; exact hZτ t ht
  have f₁ (t : ℝ) (ht : t ∈ Icc (τ - d) τ) := hfac (abs_of_pos hk) ht (h.list₁ t (hsub ht))
    (hq₁ t ht)
  have f₂ (t : ℝ) (ht : t ∈ Icc (τ - d) τ) := hfac (by rw [abs_neg, abs_of_pos hk]) ht
    (h.list₂ t (hsub ht)) (hq₂ t ht)
  intro u hu
  have hsu : Icc u τ ⊆ Icc (τ - d) τ := Icc_subset_Icc_left hu.1
  have key := pair_displacement (K := 1 + 2 * K / α) (E := E)
    (P := fun t ↦ B * t + 2 * K / α * (P₁ t + P₂ t)) hk h.heat₁ h.heat₂ hu.2 (hZ.mono hsu)
    (fun t ht ↦ hZ0 t (hsu ht)) (by fun_prop) (fun t ht ↦ by
      have ht' := hsu (Ioo_subset_Icc_self ht)
      exact (by simpa using (hasDerivAt_id t).const_mul B : HasDerivAt (fun t ↦ B * t) B t).add
        (((d₁ t ht').add (d₂ t ht')).const_mul _))
    (fun t ht ↦ by
      have b₁ := (f₁ t (hsu ht)).2
      have b₂ := (f₂ t (hsu ht)).2
      have b₃ := mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) hKα
      have b₄ : 2 * K / α * (3 / r * s + 3 / r * s) = 12 * K / α * (s / r) := by ring
      simp only [hE]
      linarith [h.k₀_le])
    (fun t ht ↦ by
      obtain ⟨a1, a2, a3⟩ := (f₁ t (hsu ht)).1
      have b1 := mul_nonneg hKα (hnn y₂ (-k) t)
      have b2 : B + 2 * K / α * min 1 (load α (y₁ t) (x t + k * (t - T))) ≤ E t := by
        simp only [hE]; linarith
      exact ⟨a1, a2.trans b2, a3.trans (mul_le_mul_of_nonneg_left b2 (by positivity))⟩)
    (fun t ht ↦ by
      obtain ⟨a1, a2, a3⟩ := (f₂ t (hsu ht)).1
      have b1 := mul_nonneg hKα (hnn y₁ k t)
      have b2 : B + 2 * K / α * min 1 (load α (y₂ t) (x t + (-k) * (t - T))) ≤ E t := by
        simp only [hE]; linarith
      exact ⟨a1, a2.trans b2, a3.trans (mul_le_mul_of_nonneg_left b2 (by positivity))⟩)
  refine key.trans ?_
  have hP₁ := m₁ hu.1
  have hP₂ := m₂ hu.1
  have hP₃ := m₁ hu.2
  have hP₄ := m₂ hu.2
  have hdiff : (P₁ τ - P₁ (τ - d)) + (P₂ τ - P₂ (τ - d)) ≤ W / κ := by
    rw [le_div_iff₀ hκ]; linarith
  have hW0 : 0 ≤ W := by
    refine le_trans (mul_nonneg hκ.le ?_) hsum
    linarith
  have hBu : B * (τ - u) ≤ B * d := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hB
  have hin : B * τ + 2 * K / α * (P₁ τ + P₂ τ) - (B * u + 2 * K / α * (P₁ u + P₂ u)) ≤
      (1 + 2 * K / (α * κ)) * (B * d + W) := by
    have c1 : 2 * K / α * ((P₁ τ + P₂ τ) - (P₁ u + P₂ u)) ≤ 2 * K / α * (W / κ) :=
      mul_le_mul_of_nonneg_left (by linarith) hKα
    have c2 : 2 * K / α * (W / κ) = 2 * K / (α * κ) * W := by field_simp
    have c3 : 0 ≤ 2 * K / (α * κ) * (B * d) := by positivity
    nlinarith
  have hc : (1 + 2 * K / α) / k ≤ (1 + 2 * K / α) / k₀ :=
    div_le_div_of_nonneg_left (by positivity) hk₀ h.k₀_le
  rw [mul_assoc]
  refine mul_le_mul (by linarith) hin ?_ (by positivity)
  have c4 : 0 ≤ B * (τ - u) := mul_nonneg hB (by linarith [hu.2])
  have c5 : 0 ≤ 2 * K / α * ((P₁ τ + P₂ τ) - (P₁ u + P₂ u)) := mul_nonneg hKα (by linarith)
  linarith

end MMSE.Bounded
