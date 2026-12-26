import Bounded.WronskianCloud
import Bounded.Cutoff
import Bounded.Wronskian

/-! Displacement of a zero of a sum of two solutions, without any smallness condition. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

variable {A₁ A₂ : ℂ → ℂ → ℂ} {κ : ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ t₀ t₁ M J Φ b α B : ℝ} {N : ℕ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {Z : ℝ → ℂ}

theorem general_coordinate (hA : Heat A₁ 0 κ I (ball c ρ₂)) (hA' : Heat A₂ 0 κ I (ball c ρ₂))
    (hI : IsOpen I) (hab : t₀ ≤ t₁) (hsub : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) (h0 : 0 ≤ ρ₁)
    (hρ : ρ₁ < ρ₂) (hb0 : 0 ≤ b)
    (hr : ∀ t ∈ Icc t₀ t₁, Represented (wronskian A₁ A₂ t) c ρ₂ N b)
    (hr' : ∀ t ∈ Icc t₀ t₁, Represented (A₁ t) c ρ₂ N b)
    (hφ : Coordinate φ L c ρ₁ M J Φ) (hJ : 0 ≤ J) (hα : 0 < α)
    (hB : B = b + 2 * N / (ρ₂ - ρ₁))
    (hf : ∀ t ∈ Icc t₀ t₁, ∃ z ∈ ball c ρ₂, A₁ t z + A₂ t z ≠ 0)
    (hZ : ContinuousOn Z (Icc t₀ t₁)) (hZc : ∀ t ∈ Icc t₀ t₁, dist (Z t) c ≤ ρ₁)
    (hZ0 : ∀ t ∈ Icc t₀ t₁, A₁ t (Z t) + A₂ t (Z t) = 0) :
    φ (Z t₀) - φ (Z t₁) ≤ (3 * M ^ 2 / (4 * α) + (4 * M * B + 3 * N * J) +
      M * (B + M / α)) * (t₁ - t₀) + 8 * N * α * log (1 + 4 * Φ / α) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound c)
  have hB0 : 0 ≤ B := by
    have : 0 < ρ₂ - ρ₁ := by linarith
    rw [hB]; positivity
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hφ.deriv z).continuousAt
  have hD := hA.joint.wronskian hA'.joint hI isOpen_ball
  have hfh := hA.add hA' hI isOpen_ball
  obtain ⟨x, E, hE, hc, hb, hl⟩ := hD.exists_points hI hsub h0 hρ hr hφ
  obtain ⟨x', E', hE', hc', hb', hl'⟩ := hA.joint.exists_points hI hsub h0 hρ hr' hφ
  have hE₃ := finite_irregular (ρ₁ := ρ₁) hfh.joint hI h0 hsub fun t ht ↦
    exists_radius_of_ne (hfh.joint.space t (hsub t ht)) hρ (hf t ht)
  set C := 3 * M ^ 2 / (4 * α) + (4 * M * B + 3 * N * J) + M * (B + M / α) with hC
  have hC2 : 0 ≤ M * (B + M / α) := by positivity
  have hC1 : 0 ≤ 3 * M ^ 2 / (4 * α) + (4 * M * B + 3 * N * J) := by positivity
  have key := cloud_projection (p := fun t ↦ Sum.elim (x t) (x' t))
    (x := fun t ↦ φ (Z t)) (D := 2 * Φ) (C := C) (E := E ∪ E' ∪
      {t ∈ Icc t₀ t₁ | ¬Regular (fun t z ↦ A₁ t z + A₂ t z) c ρ₁ ρ₂ t})
    hα (by positivity) hab ((hE.union hE').union hE₃) (hc.sum hc') (hφc.comp_continuousOn hZ)
    (fun t ht i ↦ ?_) (fun t ht hn ↦ ?_)
  · rw [Fintype.card_sum, Fintype.card_fin] at key
    refine key.trans (le_of_eq ?_)
    push_cast
    ring_nf
  · refine (abs_sub _ _).trans ?_
    rcases i with i | i
    · exact (add_le_add (hφ.bound _) (hb t ht i)).trans_eq (two_mul Φ).symm
    · exact (add_le_add (hφ.bound _) (hb' t ht i)).trans_eq (two_mul Φ).symm
  · have htI := Ioo_subset_Icc_self ht
    simp only [mem_union, not_or] at hn
    obtain ⟨R, n, y, h, β, hnN, hR1, hR2, hy, hh, hq, hβ0, hβ, hP⟩ := hl t ht hn.1.1
    obtain ⟨R', n', y', h', β', hnN', hR1', hR2', hy', hh', hq', hβ0', hβ', hP'⟩ :=
      hl' t ht hn.1.2
    have hU : closedBall c R ⊆ ball c ρ₂ := closedBall_subset_ball hR2
    have hU' : closedBall c R' ⊆ ball c ρ₂ := closedBall_subset_ball hR2'
    have hqt : (fun i ↦ φ (β (y i) t)) = fun i ↦ φ (y i) := funext fun i ↦ by rw [hβ0]
    have hqt' : (fun i ↦ φ (β' (y' i) t)) = fun i ↦ φ (y' i) := funext fun i ↦ by rw [hβ0']
    refine ⟨fun s : ℝ ↦ Sum.elim (pad N 0 fun i ↦ φ (β (y i) s)) (pad N 0 fun i ↦ φ (β' (y' i) s)),
      hq.sum hq', fun hload ↦ ?_,
      Sum.elim (pad N 0 fun i ↦ L (y i) (deriv (β (y i)) t))
        (pad N 0 fun i ↦ L (y' i) (deriv (β' (y' i)) t)), ?_, fun s hs ↦ ?_⟩
    · have hreg : Regular (fun t z ↦ A₁ t z + A₂ t z) c ρ₁ ρ₂ t := by
        by_contra hcon; exact hn.2 ⟨htI, hcon⟩
      have hZt := hZc t htI
      rw [load_sum] at hload
      simp only [hqt, hqt'] at hload
      have hp₁ := load_nonneg hα (pad N 0 fun i ↦ φ (y i)) (φ (Z t))
      have hp₂ := load_nonneg hα (pad N 0 fun i ↦ φ (y' i)) (φ (Z t))
      obtain ⟨w1, w2, -⟩ := hy.light (δ := 1) isOpen_ball hU hφ hnN hα
        (mem_closedBall.mpr (hZt.trans hR1.le)) (by linarith) (hh _ hZt)
      obtain ⟨a1, -, -⟩ := hy'.light (δ := 1) isOpen_ball hU' hφ hnN' hα
        (mem_closedBall.mpr (hZt.trans hR1'.le)) (by linarith) (hh' _ hZt)
      have hZb : Z t ∈ ball c ρ₂ := hU (mem_closedBall.mpr (hZt.trans hR1.le))
      have hZn := isOpen_ball.mem_nhds hZb
      obtain ⟨-, hv⟩ := hfh.path_deriv hI h0 (hsub t htI) hreg
        (hZ.continuousAt (Icc_mem_nhds ht.1 ht.2)) hZt
        (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hZ0 s hs)
      -- the ratio is the logarithmic derivative of the Wronskian
      have s1 := hA.joint.space t (hsub t htI)
      have s2 := hA'.joint.space t (hsub t htI)
      have d0 {w : ℂ} (hw : w ∈ ball c ρ₂) : deriv (fun z ↦ A₁ t z + A₂ t z) w =
          deriv (A₁ t) w + deriv (A₂ t) w :=
        deriv_fun_add (s1.differentiableAt (isOpen_ball.mem_nhds hw))
          (s2.differentiableAt (isOpen_ball.mem_nhds hw))
      have d1 : deriv (deriv fun z ↦ A₁ t z + A₂ t z) (Z t) =
          deriv (deriv (A₁ t)) (Z t) + deriv (deriv (A₂ t)) (Z t) := by
        rw [EventuallyEq.deriv_eq (eventually_of_mem hZn fun w hw ↦ d0 hw)]
        exact deriv_fun_add ((s1.deriv isOpen_ball).differentiableAt hZn)
          ((s2.deriv isOpen_ball).differentiableAt hZn)
      have d2 : deriv (wronskian A₁ A₂ t) (Z t) = deriv (deriv (A₁ t)) (Z t) * A₂ t (Z t) -
          A₁ t (Z t) * deriv (deriv (A₂ t)) (Z t) := by
        have e1 := (((s1.deriv isOpen_ball).differentiableAt hZn).hasDerivAt.mul
          (s2.differentiableAt hZn).hasDerivAt).sub ((s1.differentiableAt hZn).hasDerivAt.mul
            ((s2.deriv isOpen_ball).differentiableAt hZn).hasDerivAt)
        have e2 : HasDerivAt (wronskian A₁ A₂ t) _ (Z t) := e1
        rw [e2.deriv]
        ring
      have hratio : deriv (deriv fun z ↦ A₁ t z + A₂ t z) (Z t) /
          (2 * deriv (fun z ↦ A₁ t z + A₂ t z) (Z t)) =
            logDeriv (wronskian A₁ A₂ t) (Z t) / 2 := by
        rw [d0 hZb, d1, logDeriv_apply, d2, wronskian,
          ← zero_ratio_wronskian (hZ0 t htI) a1, div_div, mul_comm (2 : ℂ)]
      rw [hratio, sub_zero] at hv
      refine ⟨_, (hφ.deriv (Z t)).comp_hasDerivAt t hv, ?_⟩
      have h3 := ((L (Z t)).le_opNorm (-(logDeriv (wronskian A₁ A₂ t) (Z t) / 2))).trans
        (mul_le_mul_of_nonneg_right (hφ.norm_le _) (norm_nonneg _))
      rw [norm_neg, norm_div, Complex.norm_ofNat, Real.norm_eq_abs] at h3
      have h4 := (abs_le.mp h3).1
      have h5 : M * (‖logDeriv (wronskian A₁ A₂ t) (Z t)‖ / 2) ≤ M * (B + M / α) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [hB]
        linarith [norm_nonneg (logDeriv (wronskian A₁ A₂ t) (Z t))]
      linarith
    · have hd {β : ℂ → ℂ → ℂ} {n : ℕ} {y : Fin n → ℂ} (h1 : ∀ i, β (y i) t = y i)
          (h2 : ∀ i, DifferentiableAt ℂ (β (y i)) t) (i : Fin N) :
          HasDerivAt (fun s : ℝ ↦ pad N 0 (fun i ↦ φ (β (y i) s)) i)
            (pad N 0 (fun i ↦ L (y i) (deriv (β (y i)) t)) i) t := by
        simp only [pad]
        split_ifs with hi
        · have h3 := (hφ.deriv (β (y ⟨i, hi⟩) t)).comp_hasDerivAt t (h2 ⟨i, hi⟩).hasDerivAt.comp_ofReal
          rwa [h1] at h3
        · exact hasDerivAt_const _ _
      rintro (i | i)
      · exact hd hβ0 hβ i
      · exact hd hβ0' hβ' i
    · simp only [hqt, hqt'] at hs ⊢
      have h1 := combined_forces (V := fun w ↦ deriv (β w) t) (V' := fun w ↦ deriv (β' w) t)
        (H := logDeriv h) (H' := logDeriv h') (B := B) hnN hnN' hφ hJ hα
        (fun w hw ↦ (hh w hw).trans_eq hB.symm) (fun w hw ↦ (hh' w hw).trans_eq hB.symm) hB0
        (fun w hw ↦ group_velocity hA hA' hI isOpen_ball (hsub t htI) hU hU' hy hy'
          (mem_closedBall.mpr (hw.trans hR1.le)) (mem_closedBall.mpr (hw.trans hR1'.le))
          (hP w (mem_closedBall.mpr (hw.trans hR1.le)))
          (hP' w (mem_closedBall.mpr (hw.trans hR1'.le)))) hs
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (load_nonneg hα _ _))) h1
      rw [hC]; linarith

end MMSE.Bounded
