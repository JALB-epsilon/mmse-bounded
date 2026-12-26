import Bounded.Exceptional
import Bounded.Opposite

/-! Simple changes of a represented function. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {G G' : ℂ → ℂ} {c : ℂ} {ρ ρ' b b' : ℝ} {N N' : ℕ}

theorem Represented.mono (h : Represented G c ρ N b) (hρ : ρ' ≤ ρ) (hN : N ≤ N') (hb : b ≤ b') :
    Represented G c ρ' N' b' := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  have hs : ball c ρ' ⊆ ball c ρ := ball_subset_ball hρ
  exact ⟨n, p, k, hn.trans hN, hd.mono hs, fun z hz ↦ heq z (hs hz), fun z hz ↦ h0 z (hs hz),
    fun z hz ↦ (hk z (hs hz)).trans hb⟩

theorem Represented.congr (h : Represented G c ρ N b) (he : ∀ z ∈ ball c ρ, G' z = G z) :
    Represented G' c ρ N b := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  exact ⟨n, p, k, hn, hd, fun z hz ↦ (he z hz).trans (heq z hz), h0, hk⟩

theorem Represented.exp_mul (h : Represented G c ρ N b) (a : ℂ) :
    Represented (fun z ↦ Complex.exp (a * z) * G z) c ρ N (‖a‖ + b) := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  refine ⟨n, p, fun z ↦ Complex.exp (a * z) * k z, hn,
    DifferentiableOn.mul (by fun_prop) hd, fun z hz ↦ by dsimp only; rw [heq z hz]; ring,
    fun z hz ↦ mul_ne_zero (Complex.exp_ne_zero _) (h0 z hz), fun z hz ↦ ?_⟩
  rw [(logDeriv_twist isOpen_ball hd a hz (h0 z hz)).1]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hk z hz))

/-- Translation inside a slightly larger disc. -/
theorem Represented.translate (h : Represented G c ρ N b) {s : ℂ} (hs : ρ' + ‖s‖ ≤ ρ) :
    Represented (fun z ↦ G (z - s)) c ρ' N b := by
  obtain ⟨n, p, k, hn, hd, heq, h0, hk⟩ := h
  have hm {z : ℂ} (hz : z ∈ ball c ρ') : z - s ∈ ball c ρ := by
    rw [mem_ball_iff_norm] at hz ⊢
    calc _ = ‖(z - c) - s‖ := by congr 1; ring
      _ ≤ ‖z - c‖ + ‖s‖ := norm_sub_le _ _
      _ < ρ := by linarith
  refine ⟨n, fun i ↦ p i + s, fun z ↦ k (z - s), hn,
    hd.comp (by fun_prop) fun z hz ↦ hm hz, fun z hz ↦ ?_, fun z hz ↦ h0 _ (hm hz),
    fun z hz ↦ ?_⟩
  · dsimp only
    rw [heq _ (hm hz)]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  · have h1 : logDeriv (fun z ↦ k (z - s)) z = logDeriv k (z - s) := by
      rw [logDeriv_apply, logDeriv_apply]
      congr 1
      exact deriv_comp_sub_const _ _ _
    rw [h1]
    exact hk _ (hm hz)

theorem Heat.mono {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} {I I' U U' : Set ℂ} (h : Heat g a a₀ I U)
    (hI : I' ⊆ I) (hU : U' ⊆ U) : Heat g a a₀ I' U' :=
  ⟨⟨h.joint.cont.mono (prod_mono hI hU), fun z hz ↦ (h.joint.time z (hU hz)).mono hI,
    fun t ht ↦ (h.joint.space t (hI ht)).mono hU⟩, fun t ht z hz ↦ h.eq t (hI ht) z (hU hz)⟩

end MMSE.Bounded
