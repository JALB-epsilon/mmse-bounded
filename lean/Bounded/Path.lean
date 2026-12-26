import Bounded.Shift
import Bounded.Exceptional

/-! A continuous zero is differentiable at regular times. Two factors with opposite drifts. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {f : ℂ → ℂ → ℂ} {a a₀ : ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ r : ℝ} {Z : ℝ → ℂ}

/-- A holomorphic function that is not zero has a circle without zeros. -/
theorem exists_radius_of_ne {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball c ρ₂)) (h : ρ₁ < ρ₂)
    (hne : ∃ z ∈ ball c ρ₂, G z ≠ 0) :
    ∃ R ∈ Ioo ρ₁ ρ₂, ∀ z ∈ sphere c R, G z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  choose! ζ hζ hζ0 using hcon
  set ρ := (ρ₁ + ρ₂) / 2 with hρ
  have hinf : (ζ '' Ioo ρ₁ ρ).Infinite := by
    refine (Ioo_infinite (by linarith)).image fun x hx y hy hxy ↦ ?_
    have h1 := mem_sphere.mp (hζ x ⟨hx.1, by linarith [hx.2]⟩)
    have h2 := mem_sphere.mp (hζ y ⟨hy.1, by linarith [hy.2]⟩)
    rw [← h1, ← h2, hxy]
  obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall c ρ) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, mem_sphere.mp (hζ x ⟨hx.1, by linarith [hx.2]⟩)]
      exact hx.2.le)
  have hzb : z ∈ ball c ρ₂ := closedBall_subset_ball (by linarith) hz
  have han := hG.analyticOnNhd isOpen_ball
  rw [accPt_iff_frequently_nhdsNE] at hacc
  have h1 : ∃ᶠ w in 𝓝[≠] z, G w = 0 := hacc.mono fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := hw
    exact hζ0 x ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨w, hw, hw0⟩ := hne
  exact hw0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball c ρ₂).isPreconnected hzb h1 hw)

/-- Velocity of a continuous zero at a regular time. -/
theorem Heat.path_deriv (hf : Heat f a a₀ I (ball c ρ₂)) (hI : IsOpen I) (h0 : 0 ≤ ρ₁) {t : ℝ}
    (htI : (t : ℂ) ∈ I) (hreg : Regular f c ρ₁ ρ₂ t) (hZ : ContinuousAt Z t)
    (hZc : dist (Z t) c ≤ ρ₁) (hZ0 : ∀ᶠ s : ℝ in 𝓝 t, f s (Z s) = 0) :
    deriv (f t) (Z t) ≠ 0 ∧
      HasDerivAt Z (-(deriv (deriv (f t)) (Z t) / (2 * deriv (f t) (Z t))) - a) t := by
  obtain ⟨R, hR, hs, hd⟩ := hreg
  obtain ⟨h1, ε, b, hε, hb0, hb, hbz⟩ := hf.exists_motion hI isOpen_ball
    (h0.trans_lt hR.1) (closedBall_subset_ball hR.2) htI hs hd
    (mem_closedBall.mpr (hZc.trans hR.1.le)) hZ0.self_of_nhds
  refine ⟨h1, hb.comp_ofReal.congr_of_eventuallyEq ?_⟩
  filter_upwards [hZ0, (Complex.continuous_ofReal.tendsto t).eventually hbz,
    hZ.eventually (closedBall_mem_nhds (Z t) hε)] with s h2 h3 h4
  exact (h3 _ h4).mp h2

/-- The function with an exponential factor. -/
def twist (k : ℂ) (g : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ := Complex.exp (k * z) * g t z

theorem Heat.twist {g : ℂ → ℂ → ℂ} {k : ℂ} {U : Set ℂ} (hg : Heat g k 0 I U) (hU : IsOpen U) :
    Heat (twist k g) 0 (-(k ^ 2 / 2)) I U := by
  have hexp (z : ℂ) : HasDerivAt (fun z ↦ Complex.exp (k * z)) (Complex.exp (k * z) * (k * 1)) z :=
    ((hasDerivAt_id z).const_mul k).cexp
  have h1 (t : ℂ) (ht : t ∈ I) (z : ℂ) (hz : z ∈ U) : HasDerivAt (MMSE.Bounded.twist k g t)
      (Complex.exp (k * z) * (k * g t z + deriv (g t) z)) z := by
    have := (hexp z).mul ((hg.joint.space t ht).differentiableAt (hU.mem_nhds hz)).hasDerivAt
    convert this using 1
    ring
  have h2 (t : ℂ) (ht : t ∈ I) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (deriv (MMSE.Bounded.twist k g t))
        (Complex.exp (k * z) * (k ^ 2 * g t z + 2 * k * deriv (g t) z + deriv (deriv (g t)) z))
          z := by
    have hd := hg.joint.space t ht
    have h3 := (hexp z).mul (((hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt.const_mul k).add
      ((hd.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt)
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv (by simp only [Pi.add_apply]; ring)
    filter_upwards [hU.mem_nhds hz] with w hw using (h1 t ht w hw).deriv
  refine ⟨⟨(by fun_prop : Continuous fun q : ℂ × ℂ ↦ Complex.exp (k * q.2)).continuousOn.mul
    hg.joint.cont, fun z hz ↦ (hg.joint.time z hz).const_mul _, fun t ht z hz ↦
      (h1 t ht z hz).differentiableAt.differentiableWithinAt⟩, fun t ht z hz ↦ ?_⟩
  have h3 : deriv (fun s ↦ MMSE.Bounded.twist k g s z) t
      = Complex.exp (k * z) * deriv (fun s ↦ g s z) t := deriv_const_mul_field _
  rw [h3, hg.eq t ht z hz, (h2 t ht z hz).deriv]
  simp only [MMSE.Bounded.twist]
  ring

theorem Heat.add {f g : ℂ → ℂ → ℂ} {U : Set ℂ} (hf : Heat f a a₀ I U) (hg : Heat g a a₀ I U)
    (hI : IsOpen I) (hU : IsOpen U) : Heat (fun t z ↦ f t z + g t z) a a₀ I U := by
  refine ⟨⟨hf.joint.cont.add hg.joint.cont, fun z hz ↦ (hf.joint.time z hz).add
    (hg.joint.time z hz), fun t ht ↦ (hf.joint.space t ht).add (hg.joint.space t ht)⟩,
    fun t ht z hz ↦ ?_⟩
  have hdf := (hf.joint.space t ht)
  have hdg := (hg.joint.space t ht)
  have hzU := hU.mem_nhds hz
  have h1 : deriv (fun z ↦ f t z + g t z) =ᶠ[𝓝 z] fun z ↦ deriv (f t) z + deriv (g t) z := by
    filter_upwards [hzU] with w hw
    exact deriv_fun_add (hdf.differentiableAt (hU.mem_nhds hw))
      (hdg.differentiableAt (hU.mem_nhds hw))
  rw [deriv_fun_add ((hf.joint.time z hz).differentiableAt (hI.mem_nhds ht))
    ((hg.joint.time z hz).differentiableAt (hI.mem_nhds ht)), hf.eq t ht z hz, hg.eq t ht z hz,
    h1.deriv_eq, h1.eq_of_nhds, deriv_fun_add ((hdf.deriv hU).differentiableAt hzU)
      ((hdg.deriv hU).differentiableAt hzU)]
  ring

/-- At a zero of the sum the ratio of derivatives is given by the two logarithmic
derivatives. -/
theorem ratio_at_zero {A B : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hA : DifferentiableOn ℂ A U)
    (hB : DifferentiableOn ℂ B U) {z : ℂ} (hz : z ∈ U) (hA0 : A z ≠ 0) (h0 : A z + B z = 0) :
    deriv (fun z ↦ A z + B z) z = A z * (logDeriv A z - logDeriv B z) ∧
    deriv (deriv fun z ↦ A z + B z) z = A z * ((logDeriv A z + logDeriv B z) *
      (logDeriv A z - logDeriv B z) + (deriv (logDeriv A) z - deriv (logDeriv B) z)) := by
  have hzU := hU.mem_nhds hz
  have hBA : B z = -A z := by linear_combination h0
  have hB0 : B z ≠ 0 := by rw [hBA]; exact neg_ne_zero.mpr hA0
  have h1 : deriv (fun z ↦ A z + B z) =ᶠ[𝓝 z] fun z ↦ deriv A z + deriv B z := by
    filter_upwards [hzU] with w hw
    exact deriv_fun_add (hA.differentiableAt (hU.mem_nhds hw)) (hB.differentiableAt (hU.mem_nhds hw))
  have hlog (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F U) (hF0 : F z ≠ 0) :
      deriv (deriv F) z = F z * (deriv (logDeriv F) z + logDeriv F z ^ 2) := by
    have h2 := ((hF.deriv hU).differentiableAt hzU).hasDerivAt.div
      (hF.differentiableAt hzU).hasDerivAt hF0
    have h3 : deriv (logDeriv F) z = _ := h2.deriv
    rw [h3, logDeriv_apply]
    field_simp
    ring
  constructor
  · rw [h1.eq_of_nhds, logDeriv_apply, logDeriv_apply]
    field_simp
    rw [hBA]
    ring
  · rw [h1.deriv_eq, deriv_fun_add ((hA.deriv hU).differentiableAt hzU)
      ((hB.deriv hU).differentiableAt hzU), hlog A hA hA0, hlog B hB hB0, hBA]
    ring

end MMSE.Bounded
