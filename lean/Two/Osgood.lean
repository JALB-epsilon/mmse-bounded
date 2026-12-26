import Bounded.Joint
import Mathlib.Analysis.Calculus.MeanValue

/-! A jointly continuous and separately holomorphic function is differentiable in both variables. -/

noncomputable section
open Metric Set Filter Topology Asymptotics

namespace MMSE.Two
open Bounded

theorem joint_hasFDerivAt {g : ℂ → ℂ → ℂ} {I U : Set ℂ} (hg : Joint g I U) (hI : IsOpen I)
    (hU : IsOpen U) {q₀ : ℂ × ℂ} (h1 : q₀.1 ∈ I) (h2 : q₀.2 ∈ U) :
    HasFDerivAt (Function.uncurry g)
      (deriv (fun t ↦ g t q₀.2) q₀.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
        deriv (g q₀.1) q₀.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) q₀ := by
  obtain ⟨t₀, w₀⟩ := q₀
  simp only at h1 h2 ⊢
  set A := deriv (fun t ↦ g t w₀) t₀
  set D := deriv (g t₀) w₀ with hD
  have hA : HasDerivAt (fun t ↦ g t w₀) A t₀ :=
    ((hg.time w₀ h2).differentiableAt (hI.mem_nhds h1)).hasDerivAt
  have hm : I ×ˢ U ∈ 𝓝 (t₀, w₀) := (hI.prod hU).mem_nhds ⟨h1, h2⟩
  have hc : ContinuousAt (fun q : ℂ × ℂ ↦ deriv (g q.1) q.2) (t₀, w₀) :=
    (hg.deriv_space hI hU).cont.continuousAt hm
  rw [hasFDerivAt_iff_isLittleO]
  -- the part in the second variable
  have s1 : (fun q : ℂ × ℂ ↦ g q.1 q.2 - g q.1 w₀ - D * (q.2 - w₀)) =o[𝓝 (t₀, w₀)]
      fun q ↦ q - (t₀, w₀) := by
    refine isLittleO_iff.mpr fun η hη ↦ ?_
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Metric.tendsto_nhds.mp hc η hη).and hm)
    filter_upwards [ball_mem_nhds (t₀, w₀) hδ] with q hq
    have hq' := mem_ball.mp hq
    rw [Prod.dist_eq, max_lt_iff] at hq'
    have hin (w : ℂ) (hw : w ∈ ball w₀ δ) : (q.1, w) ∈ ball (t₀, w₀) δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hq'.1, hw⟩
    have h3 := (convex_ball w₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w ↦ g q.1 w - D * w) (f' := fun w ↦ deriv (g q.1) w - D) (C := η)
      (fun w hw ↦ by
        have h4 := (hb _ (hin w hw)).2
        have h5 := ((hg.space q.1 h4.1).differentiableAt (hU.mem_nhds h4.2)).hasDerivAt
        simpa using (h5.sub ((hasDerivAt_id w).const_mul D)).hasDerivWithinAt)
      (fun w hw ↦ by
        have h4 := (hb _ (hin w hw)).1
        rw [dist_eq_norm] at h4
        exact h4.le) (mem_ball_self hδ) (mem_ball.mpr hq'.2)
    have e : g q.1 q.2 - g q.1 w₀ - D * (q.2 - w₀) =
        (g q.1 q.2 - D * q.2) - (g q.1 w₀ - D * w₀) := by ring
    rw [e]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    exact norm_snd_le (q - (t₀, w₀))
  have s2 : (fun q : ℂ × ℂ ↦ g q.1 w₀ - g t₀ w₀ - A * (q.1 - t₀)) =o[𝓝 (t₀, w₀)]
      fun q ↦ q - (t₀, w₀) := by
    have h3 : (fun t ↦ g t w₀ - g t₀ w₀ - A * (t - t₀)) =o[𝓝 t₀] fun t ↦ t - t₀ := by
      refine (hasDerivAt_iff_isLittleO.mp hA).congr_left fun t ↦ ?_
      rw [smul_eq_mul]; ring
    refine (h3.comp_tendsto (continuous_fst.tendsto (t₀, w₀))).trans_isBigO ?_
    exact isBigO_of_le _ fun q ↦ norm_fst_le (q - (t₀, w₀))
  refine (s1.add s2).congr_left fun q ↦ ?_
  simp only [Function.uncurry, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub]
  ring

theorem joint_differentiableOn {g : ℂ → ℂ → ℂ} {I U : Set ℂ} (hg : Joint g I U) (hI : IsOpen I)
    (hU : IsOpen U) : DifferentiableOn ℂ (Function.uncurry g) (I ×ˢ U) := fun _ hq ↦
  (joint_hasFDerivAt hg hI hU hq.1 hq.2).differentiableAt.differentiableWithinAt

end MMSE.Two
