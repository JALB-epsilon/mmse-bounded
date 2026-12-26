import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-! A contraction with a holomorphic parameter, and holomorphic integrals. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two

variable {Φ : ℂ → ℂ → ℂ} {c t : ℂ} {r ρ : ℝ}

/-- Solutions are controlled by the residual. -/
theorem residual (hL : ∀ w ∈ closedBall (0 : ℂ) ρ, ∀ w' ∈ closedBall (0 : ℂ) ρ,
      ‖(Φ t w - 2 * w) - (Φ t w' - 2 * w')‖ ≤ ‖w - w'‖) {w w' : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) ρ) (hw' : w' ∈ closedBall (0 : ℂ) ρ) :
    ‖w - w'‖ ≤ ‖Φ t w - Φ t w'‖ := by
  have h1 := hL w hw w' hw'
  have e : 2 * (w - w') = (Φ t w - Φ t w') - ((Φ t w - 2 * w) - (Φ t w' - 2 * w')) := by ring
  have h2 := norm_sub_le (Φ t w - Φ t w') ((Φ t w - 2 * w) - (Φ t w' - 2 * w'))
  rw [← e, norm_mul, Complex.norm_ofNat] at h2
  linarith

/-- **A holomorphic family of solutions.** -/
theorem exists_solution (hρ : 0 ≤ ρ)
    (hd : ∀ W : ℂ → ℂ, DifferentiableOn ℂ W (ball c r) → MapsTo W (ball c r) (closedBall 0 ρ) →
      DifferentiableOn ℂ (fun t ↦ Φ t (W t)) (ball c r))
    (hL : ∀ t ∈ ball c r, ∀ w ∈ closedBall (0 : ℂ) ρ, ∀ w' ∈ closedBall (0 : ℂ) ρ,
      ‖(Φ t w - 2 * w) - (Φ t w' - 2 * w')‖ ≤ ‖w - w'‖)
    (h0 : ∀ t ∈ ball c r, ‖Φ t 0‖ ≤ ρ) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball c r) ∧ ∀ t ∈ ball c r,
      ‖W t‖ ≤ ‖Φ t 0‖ ∧ Φ t (W t) = 0 := by
  let S : ℕ → ℂ → ℂ := fun n ↦ Nat.rec (fun _ ↦ 0) (fun _ w t ↦ w t - Φ t (w t) / 2) n
  have hS (n : ℕ) (t : ℂ) : S (n + 1) t = S n t - Φ t (S n t) / 2 := rfl
  have z0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ
  have step (t : ℂ) (ht : t ∈ ball c r) {w w' : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ)
      (hw' : w' ∈ closedBall (0 : ℂ) ρ) :
      ‖(w - Φ t w / 2) - (w' - Φ t w' / 2)‖ ≤ 1 / 2 * ‖w - w'‖ := by
    have e : (w - Φ t w / 2) - (w' - Φ t w' / 2) =
        -(1 / 2) * ((Φ t w - 2 * w) - (Φ t w' - 2 * w')) := by ring
    rw [e, norm_mul]
    have h1 := hL t ht w hw w' hw'
    have h2 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    gcongr
  have maps (n : ℕ) : MapsTo (S n) (ball c r) (closedBall 0 ρ) := by
    induction n with
    | zero => exact fun t _ ↦ z0
    | succ n ih =>
      intro t ht
      have h1 := step t ht (ih ht) z0
      have h2 := h0 t ht
      have h3 := mem_closedBall_zero_iff.mp (ih ht)
      rw [mem_closedBall_zero_iff, hS]
      have e : S n t - Φ t (S n t) / 2 =
          ((S n t - Φ t (S n t) / 2) - (0 - Φ t 0 / 2)) + -(Φ t 0 / 2) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_div, Complex.norm_ofNat]
      rw [sub_zero] at h1
      linarith
  have diff (n : ℕ) : DifferentiableOn ℂ (S n) (ball c r) := by
    induction n with
    | zero => exact differentiableOn_const 0
    | succ n ih => exact ih.sub ((hd (S n) ih (maps n)).div_const 2)
  have cons (t : ℂ) (ht : t ∈ ball c r) (n : ℕ) : dist (S n t) (S (n + 1) t) ≤ ρ * (1 / 2) ^ n := by
    induction n with
    | zero =>
      have := mem_closedBall_zero_iff.mp (maps 1 ht)
      rw [pow_zero, mul_one, dist_comm, dist_eq_norm]
      change ‖S 1 t - 0‖ ≤ ρ
      rwa [sub_zero]
    | succ n ih =>
      have h1 : ‖S (n + 1) t - S (n + 1 + 1) t‖ ≤ 1 / 2 * ‖S n t - S (n + 1) t‖ :=
        step t ht (maps n ht) (maps (n + 1) ht)
      rw [← dist_eq_norm, ← dist_eq_norm] at h1
      refine h1.trans ?_
      rw [pow_succ]
      linarith
  choose! W hW using fun t (ht : t ∈ ball c r) ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) ρ (by norm_num) (cons t ht))
  have near (t : ℂ) (ht : t ∈ ball c r) (n : ℕ) : dist (S n t) (W t) ≤ 2 * ρ * (1 / 2) ^ n := by
    have := dist_le_of_le_geometric_of_tendsto (1 / 2) ρ (by norm_num) (cons t ht) (hW t ht) n
    refine this.trans_eq ?_
    ring
  have hWm : MapsTo W (ball c r) (closedBall 0 ρ) := fun t ht ↦
    isClosed_closedBall.mem_of_tendsto (hW t ht) (Eventually.of_forall fun n ↦ maps n ht)
  have hzero (t : ℂ) (ht : t ∈ ball c r) : Φ t (W t) = 0 := by
    have h1 : Tendsto (fun n ↦ S (n + 1) t) atTop (𝓝 (W t - Φ t (W t) / 2)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ step t ht (maps n ht) (hWm ht)) ?_)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (hW t ht)).const_mul (1 / 2)
      rwa [mul_zero] at h2
    have h2 := tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).mpr (hW t ht))
    have h3 : Φ t (W t) / 2 = 0 := by linear_combination -h2
    simpa using h3
  refine ⟨W, ?_, fun t ht ↦ ⟨?_, hzero t ht⟩⟩
  · refine TendstoLocallyUniformlyOn.differentiableOn (F := S) (φ := atTop) ?_
      (Eventually.of_forall diff) isOpen_ball
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    refine Metric.tendstoUniformlyOn_iff.mpr fun η hη ↦ ?_
    have h1 : Tendsto (fun n : ℕ ↦ 2 * ρ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * ρ)
    filter_upwards [h1.eventually (gt_mem_nhds hη)] with n hn t ht
    rw [dist_comm]
    exact (near t ht n).trans_lt hn
  · have h1 := residual (hL t ht) (hWm ht) z0
    rwa [sub_zero, hzero t ht, zero_sub, norm_neg] at h1

/-- An integral of holomorphic functions with a jointly continuous integrand is holomorphic. -/
theorem holo_int {g : ℂ → ℝ → ℂ} (hd : ∀ θ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (g · θ) (ball c r))
    (hc : ContinuousOn (Function.uncurry g) (ball c r ×ˢ Icc 0 1)) :
    DifferentiableOn ℂ (fun t ↦ ∫ θ in (0 : ℝ)..1, g t θ) (ball c r) := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, closedBall t₀ (2 * δ) ⊆ ball c r := by
    obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀
    exact ⟨η / 4, by positivity, (closedBall_subset_ball (by linarith)).trans h1⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ (2 * δ)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hc.mono (prod_mono hsub le_rfl))
  have hslice (t : ℂ) (ht : t ∈ ball c r) : ContinuousOn (g t) (Icc 0 1) :=
    hc.comp (f := fun θ : ℝ ↦ (t, θ)) (by fun_prop) fun θ hθ ↦ ⟨ht, hθ⟩
  have hmeas (t : ℂ) (ht : t ∈ ball c r) :
      AEStronglyMeasurable (g t) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact ((hslice t ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hin (t : ℂ) (ht : t ∈ ball t₀ δ) : t ∈ ball c r :=
    hsub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht))
  have hder (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℂ) (ht : t ∈ ball t₀ δ) :
      HasDerivAt (g · θ) (deriv (g · θ) t) t :=
    ((hd θ hθ).differentiableAt (isOpen_ball.mem_nhds (hin t ht))).hasDerivAt
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := fun t θ ↦ deriv (g · θ) t) (bound := fun _ ↦ M / δ) (a := 0) (b := 1)
    (μ := volume) (ball_mem_nhds t₀ hδ)
    (by filter_upwards [isOpen_ball.mem_nhds ht₀] with t ht using hmeas t ht)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hslice t₀ ht₀)) ?_ ?_
    intervalIntegrable_const ?_).2
  · exact key.differentiableAt
  · -- the derivative is a limit of difference quotients
    have hs : Tendsto (fun n : ℕ ↦ ((δ / (n + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h1
      · have : δ / ((n : ℝ) + 2) ≠ 0 := by positivity
        exact Complex.ofReal_ne_zero.mpr this
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) θ ↦ (((δ / (n + 2) : ℝ) : ℂ))⁻¹ • (g (t₀ + ((δ / (n + 2) : ℝ) : ℂ)) θ - g t₀ θ))
      (fun n ↦ ?_) ?_
    · have h1 : t₀ + ((δ / (n + 2) : ℝ) : ℂ) ∈ ball t₀ δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      exact ((hmeas _ (hin _ h1)).sub (hmeas t₀ ht₀)).const_smul (((δ / (n + 2) : ℝ) : ℂ))⁻¹
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [uIoc_of_le zero_le_one] at hθ
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp
        (hder θ (Ioc_subset_Icc_self hθ) t₀ (mem_ball_self hδ))
      exact h1.comp hs
  · refine Eventually.of_forall fun θ hθ t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at hθ
    have hθ' := Ioc_subset_Icc_self hθ
    have h1 : closedBall t δ ⊆ closedBall t₀ (2 * δ) := by
      refine closedBall_subset_closedBall' ?_
      have := (mem_ball.mp ht).le
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (((hd θ hθ').mono (h1.trans hsub)).diffContOnCl_ball le_rfl) fun s hs ↦ ?_
    exact hM (s, θ) ⟨h1 (sphere_subset_closedBall hs), hθ'⟩
  · refine Eventually.of_forall fun θ hθ t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at hθ
    exact hder θ (Ioc_subset_Icc_self hθ) t ht

end MMSE.Two
