import Bounded.Heat

/-! Derivative along a path, and removal of a constant drift. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I U : Set ℂ} {t₀ : ℂ}

/-- Chain rule along a differentiable path in space. -/
theorem Joint.hasDerivAt_path (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U) (ht₀ : t₀ ∈ I)
    {b : ℂ → ℂ} {v : ℂ} (hb : HasDerivAt b v t₀) (hbU : b t₀ ∈ U) :
    HasDerivAt (fun t ↦ g t (b t))
      (deriv (fun t ↦ g t (b t₀)) t₀ + v * deriv (g t₀) (b t₀)) t₀ := by
  set y := b t₀ with hy
  set D := deriv (g t₀) y with hD
  have hgt := ((hg.time y hbU).differentiableAt (hI.mem_nhds ht₀)).hasDerivAt
  have h1 : (fun t ↦ g t (b t) - g t y - D * (b t - y)) =o[𝓝 t₀] fun t ↦ b t - y := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    have hc := ((hg.deriv_space hI hUo).cont.continuousAt
      ((hI.prod hUo).mem_nhds (⟨ht₀, hbU⟩ : (t₀, y) ∈ I ×ˢ U)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Metric.continuousAt_iff'.mp hc η hη).and ((hI.prod hUo).mem_nhds ⟨ht₀, hbU⟩))
    filter_upwards [ball_mem_nhds t₀ hδ, hb.continuousAt.eventually (ball_mem_nhds y hδ)]
      with t ht hbt
    have hmem {z : ℂ} (hz : z ∈ ball y δ) : (t, z) ∈ ball (t₀, y) δ := by
      rw [← ball_prod_same]; exact ⟨ht, hz⟩
    have h2 := (convex_ball y δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z ↦ g t z - D * z) (f' := fun z ↦ deriv (g t) z - D) (C := η) (x := y)
      (y := b t) (fun z hz ↦ by
        have h3 := (hδs _ (hmem hz)).2
        have h4 := ((hg.space t h3.1).differentiableAt (hUo.mem_nhds h3.2)).hasDerivAt
        have h5 := h4.sub ((hasDerivAt_id z).const_mul D)
        rw [mul_one] at h5
        exact h5.hasDerivWithinAt)
      (fun z hz ↦ by
        have h3 := (hδs _ (hmem hz)).1
        rw [dist_eq_norm] at h3
        exact h3.le) (mem_ball_self hδ) hbt
    refine (le_of_eq ?_).trans h2
    congr 1
    ring
  have h3 := h1.trans_isBigO hb.isBigO_sub
  rw [hasDerivAt_iff_isLittleO]
  refine ((h3.add ((hb.isLittleO.const_mul_left D).add hgt.isLittleO))).congr' ?_
    EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  simp only [smul_eq_mul, ← hy]
  ring

/-- Motion of the space variable with constant velocity. -/
def shift (g : ℂ → ℂ → ℂ) (a s : ℂ) (t z : ℂ) : ℂ := g t (z - a * (t - s))

/-- The shifted function is a solution without drift, where it is defined. -/
theorem Heat.shift {a a₀ s : ℂ} (hg : Heat g a a₀ I U) (hI : IsOpen I) (hUo : IsOpen U)
    {W : Set ℂ} (hWU : ∀ t ∈ I, ∀ z ∈ W, z - a * (t - s) ∈ U) :
    Heat (shift g a s) 0 a₀ I W := by
  have hpath (t z : ℂ) (ht : t ∈ I) (hz : z ∈ W) :
      HasDerivAt (fun t ↦ g t (z - a * (t - s)))
        (deriv (fun u ↦ g u (z - a * (t - s))) t + -(a * 1) * deriv (g t) (z - a * (t - s))) t :=
    hg.joint.hasDerivAt_path hI hUo ht
      ((((hasDerivAt_id t).sub_const s).const_mul a).const_sub z) (hWU t ht z hz)
  have hspace (G : ℂ → ℂ) (t z : ℂ) :
      deriv (fun z ↦ G (z - a * (t - s))) z = deriv G (z - a * (t - s)) :=
    deriv_comp_sub_const _ _ _
  refine ⟨⟨?_, fun z hz t ht ↦ (hpath t z ht hz).differentiableAt.differentiableWithinAt,
    fun t ht z hz ↦ ?_⟩, fun t ht z hz ↦ ?_⟩
  · exact hg.joint.cont.comp (f := fun q : ℂ × ℂ ↦ (q.1, q.2 - a * (q.1 - s))) (by fun_prop)
      fun q hq ↦ ⟨hq.1, hWU q.1 hq.1 q.2 hq.2⟩
  · exact (((hg.joint.space t ht).differentiableAt (hUo.mem_nhds (hWU t ht z hz))).comp z
      (by fun_prop)).differentiableWithinAt
  · have h1 : (fun u ↦ MMSE.Bounded.shift g a s u z) = fun u ↦ g u (z - a * (u - s)) := rfl
    have h2 : MMSE.Bounded.shift g a s t = fun z ↦ g t (z - a * (t - s)) := rfl
    have h3 : deriv (fun z ↦ g t (z - a * (t - s))) = fun z ↦ deriv (g t) (z - a * (t - s)) :=
      funext fun z ↦ hspace _ t z
    rw [h1, (hpath t z ht hz).deriv, hg.eq t ht _ (hWU t ht z hz), h2, h3, hspace]
    ring

end MMSE.Bounded
