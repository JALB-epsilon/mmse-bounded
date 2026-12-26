import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! Functions holomorphic in time and in space, and circle integrals that depend on time. -/

noncomputable section
open Set Metric Real Filter Topology MeasureTheory
open scoped Interval

namespace MMSE.Bounded

/-- Derivative of a circle integral in a parameter. -/
theorem hasDerivAt_circleIntegral {φ : ℂ → ℂ → ℂ} {t₀ c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 ≤ R)
    (hc : ContinuousOn (fun q : ℂ × ℂ ↦ φ q.1 q.2) (closedBall t₀ ρ ×ˢ sphere c R))
    (hd : ∀ z ∈ sphere c R, DifferentiableOn ℂ (fun t ↦ φ t z) (ball t₀ ρ)) :
    HasDerivAt (fun t ↦ ∮ z in C(c, R), φ t z)
      (∮ z in C(c, R), deriv (fun s ↦ φ s z) t₀) t₀ := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t₀ ρ).prod (isCompact_sphere c R)
    ).exists_bound_of_continuousOn hc
  have hm (θ : ℝ) : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR θ
  let F : ℂ → ℝ → ℂ := fun t θ ↦ deriv (circleMap c R) θ • φ t (circleMap c R θ)
  let F' : ℂ → ℝ → ℂ := fun t θ ↦
    deriv (circleMap c R) θ • deriv (fun s ↦ φ s (circleMap c R θ)) t
  have hdc : Continuous (deriv (circleMap c R)) := by
    have : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * Complex.I :=
      funext fun θ ↦ deriv_circleMap c R θ
    rw [this]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hFc {t : ℂ} (ht : t ∈ closedBall t₀ ρ) : Continuous (F t) := by
    refine hdc.smul (continuous_iff_continuousAt.mpr fun θ ↦ ?_)
    have h1 : ContinuousOn (fun θ : ℝ ↦ φ t (circleMap c R θ)) univ :=
      hc.comp (f := fun θ : ℝ ↦ (t, circleMap c R θ))
        (continuous_const.prodMk (continuous_circleMap c R)).continuousOn
        fun θ _ ↦ ⟨ht, hm θ⟩
    exact (continuousOn_univ.mp h1).continuousAt
  have hderiv {t : ℂ} (ht : t ∈ ball t₀ (ρ / 2)) (θ : ℝ) :
      HasDerivAt (fun s ↦ φ s (circleMap c R θ)) (deriv (fun s ↦ φ s (circleMap c R θ)) t) t :=
    ((hd _ (hm θ)).differentiableAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) ht))).hasDerivAt
  have hbound {t : ℂ} (ht : t ∈ ball t₀ (ρ / 2)) (θ : ℝ) :
      ‖deriv (fun s ↦ φ s (circleMap c R θ)) t‖ ≤ B / (ρ / 2) := by
    have hsub : closedBall t (ρ / 2) ⊆ ball t₀ ρ :=
      closedBall_subset_ball' (by linarith [mem_ball.mp ht])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ)
      ((hd _ (hm θ)).diffContOnCl_ball hsub) fun s hs ↦
        hB (s, circleMap c R θ) ⟨ball_subset_closedBall (hsub (sphere_subset_closedBall hs)), hm θ⟩
  have ht₀ : t₀ ∈ ball t₀ (ρ / 2) := mem_ball_self (half_pos hρ)
  -- the derivative is a limit of continuous functions
  have hmeas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ι 0 (2 * π))) := by
    let u : ℕ → ℂ := fun n ↦ t₀ + ((ρ / 2 / (n + 1) : ℝ) : ℂ)
    have hu0 (n : ℕ) : (0 : ℝ) < ρ / 2 / (n + 1) := by positivity
    have hu (n : ℕ) : u n ∈ closedBall t₀ ρ := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hu0 n).le]
      have h1 : ρ / 2 / ((n : ℝ) + 1) ≤ ρ / 2 := div_le_self (by positivity) (by simp)
      linarith
    have hlim : Tendsto u atTop (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ ρ / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        simpa [u] using h2.const_add t₀
      · simp only [u, mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact (hu0 n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n θ ↦ (u n - t₀)⁻¹ • (F (u n) θ - F t₀ θ)) (fun n ↦ ?_)
      (Eventually.of_forall fun θ ↦ ?_)
    · exact (((hFc (hu n)).sub (hFc (mem_closedBall_self hρ.le))).const_smul _
        ).aestronglyMeasurable
    · have h1 := ((hderiv ht₀ θ).const_smul (deriv (circleMap c R) θ)).tendsto_slope.comp hlim
      exact h1
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (F := F) (F' := F') (x₀ := t₀)
    (bound := fun θ ↦ ‖deriv (circleMap c R) θ‖ * (B / (ρ / 2)))
    (ball_mem_nhds t₀ (half_pos hρ))
    (eventually_of_mem (closedBall_mem_nhds t₀ hρ) fun t ht ↦ (hFc ht).aestronglyMeasurable)
    ((hFc (mem_closedBall_self hρ.le)).intervalIntegrable _ _) hmeas
    (Eventually.of_forall fun θ _ t ht ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hbound ht θ) (norm_nonneg _))
    ((hdc.norm.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ t ht ↦
      (hderiv ht θ).const_smul (deriv (circleMap c R) θ))
  exact key.2

/-- A circle integral is holomorphic in a parameter. -/
theorem differentiableAt_circleIntegral {φ : ℂ → ℂ → ℂ} {t₀ c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 ≤ R)
    (hc : ContinuousOn (fun q : ℂ × ℂ ↦ φ q.1 q.2) (closedBall t₀ ρ ×ˢ sphere c R))
    (hd : ∀ z ∈ sphere c R, DifferentiableOn ℂ (fun t ↦ φ t z) (ball t₀ ρ)) :
    DifferentiableAt ℂ (fun t ↦ ∮ z in C(c, R), φ t z) t₀ :=
  (hasDerivAt_circleIntegral hρ hR hc hd).differentiableAt

/-- Continuous in both variables and holomorphic in each. -/
structure Joint (g : ℂ → ℂ → ℂ) (I U : Set ℂ) : Prop where
  cont : ContinuousOn (fun q : ℂ × ℂ ↦ g q.1 q.2) (I ×ˢ U)
  time : ∀ z ∈ U, DifferentiableOn ℂ (fun t ↦ g t z) I
  space : ∀ t ∈ I, DifferentiableOn ℂ (g t) U

variable {g : ℂ → ℂ → ℂ} {I U : Set ℂ}

/-- The space derivative has the same properties. -/
theorem Joint.deriv_space (hg : Joint g I U) (hI : IsOpen I) (hU : IsOpen U) :
    Joint (fun t z ↦ deriv (g t) z) I U := by
  refine ⟨fun ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩ ↦ ?_, fun z₀ hz₀ t₀ ht₀ ↦ ?_, fun t ht ↦ (hg.space t ht).deriv hU⟩
  · simp only at ht₀ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
    have hc0 : ContinuousAt (deriv (g t₀)) z₀ :=
      ((hg.space t₀ ht₀).deriv hU).continuousOn.continuousAt (hU.mem_nhds hz₀)
    rw [Metric.continuousAt_iff'] at hc0 ⊢
    intro η hη
    -- uniform closeness of the functions on a disc
    have hunif : ∀ᶠ t in 𝓝 t₀, ∀ ζ ∈ closedBall z₀ ε, ‖g t ζ - g t₀ ζ‖ < η / 2 * (ε / 2) := by
      refine (isCompact_closedBall z₀ ε).eventually_forall_of_forall_eventually
        (P := fun t ζ ↦ ‖g t ζ - g t₀ ζ‖ < η / 2 * (ε / 2)) fun ζ hζ ↦ ?_
      have h1 : ContinuousAt (fun q : ℂ × ℂ ↦ g q.1 q.2) (t₀, ζ) :=
        hg.cont.continuousAt ((hI.prod hU).mem_nhds ⟨ht₀, hεU hζ⟩)
      have h2 : ContinuousAt (fun q : ℂ × ℂ ↦ g t₀ q.2) (t₀, ζ) :=
        ((hg.space t₀ ht₀).continuousOn.continuousAt (hU.mem_nhds (hεU hζ))).comp
          continuousAt_snd
      have h3 := (h1.sub h2).norm
      refine h3.eventually_lt_const ?_
      simp only [sub_self, norm_zero]
      positivity
    have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (t₀, z₀), q.1 ∈ I ∧
        ∀ ζ ∈ closedBall z₀ ε, ‖g q.1 ζ - g t₀ ζ‖ < η / 2 * (ε / 2) :=
      (continuous_fst.tendsto (t₀, z₀)).eventually ((hI.eventually_mem ht₀).and hunif)
    have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (t₀, z₀), q.2 ∈ ball z₀ (ε / 2) ∧
        dist (deriv (g t₀) q.2) (deriv (g t₀) z₀) < η / 2 :=
      (continuous_snd.tendsto (t₀, z₀)).eventually
        ((isOpen_ball.eventually_mem (mem_ball_self (half_pos hε))).and (hc0 _ (half_pos hη)))
    filter_upwards [e1, e2] with ⟨t, z⟩ ⟨htI, ht⟩ ⟨hz, hzd⟩
    simp only at htI ht hz hzd ⊢
    have hsub : closedBall z (ε / 2) ⊆ closedBall z₀ ε :=
      closedBall_subset_closedBall' (by linarith [mem_ball.mp hz])
    have hzU : z ∈ U := hεU (hsub (mem_closedBall_self (by positivity)))
    have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun ζ ↦ g t ζ - g t₀ ζ) (half_pos hε)
      (((hg.space t htI).sub (hg.space t₀ ht₀)).diffContOnCl_ball (hsub.trans hεU))
      fun ζ hζ ↦ (ht ζ (hsub (sphere_subset_closedBall hζ))).le
    rw [mul_div_cancel_right₀ _ (by positivity),
      deriv_fun_sub ((hg.space t htI).differentiableAt (hU.mem_nhds hzU))
        ((hg.space t₀ ht₀).differentiableAt (hU.mem_nhds hzU)), ← dist_eq_norm] at h4
    calc _ ≤ dist (deriv (g t) z) (deriv (g t₀) z) + dist (deriv (g t₀) z) (deriv (g t₀) z₀) :=
          dist_triangle _ _ _
      _ < η := by linarith
  · -- Cauchy's formula for the derivative
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
    obtain ⟨ρ, hρ, hρI⟩ := nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds ht₀)
    have h1 : DifferentiableAt ℂ
        (fun t ↦ ∮ ζ in C(z₀, ε), ((ζ - z₀) ^ 2)⁻¹ • g t ζ) t₀ := by
      have hne : ∀ ζ ∈ sphere z₀ ε, (ζ - z₀) ^ 2 ≠ 0 := fun ζ hζ ↦ by
        refine pow_ne_zero 2 (norm_pos_iff.mp ?_)
        rw [mem_sphere_iff_norm.mp hζ]; exact hε
      refine differentiableAt_circleIntegral hρ hε.le ?_ fun ζ hζ ↦ ?_
      · refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun q hq ↦ hne q.2 hq.2)
          (hg.cont.mono (prod_mono hρI (sphere_subset_closedBall.trans hεU)))
      · exact ((hg.time ζ (hεU (sphere_subset_closedBall hζ))).mono
          (ball_subset_closedBall.trans hρI)).const_smul ((ζ - z₀) ^ 2)⁻¹
    refine (h1.const_smul ((2 * π * Complex.I : ℂ)⁻¹)).congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds ht₀] with t ht
    exact (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hεU
      (hg.space t ht) (mem_ball_self hε)).symm

end MMSE.Bounded
