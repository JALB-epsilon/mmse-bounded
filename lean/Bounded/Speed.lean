import Bounded.Opposite
import Bounded.Half
import Bounded.Transfer

/-! Velocity of a zero of the sum in terms of the logarithmic derivatives of the factors. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

/-- The sum of the two factors with their exponentials. -/
def pair (k : ℝ) (g₁ g₂ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  Complex.exp (k * z) * g₁ t z + Complex.exp (-k * z) * g₂ t z

theorem heat_pair {k : ℝ} {g₁ g₂ : ℂ → ℂ → ℂ} (h₁ : Heat g₁ k 0 univ univ)
    (h₂ : Heat g₂ (-k) 0 univ univ) :
    Heat (pair k g₁ g₂) 0 (-((k : ℂ) ^ 2 / 2)) univ univ := by
  have h := h₂.twist isOpen_univ
  rw [neg_sq] at h
  exact (h₁.twist isOpen_univ).add h isOpen_univ isOpen_univ

/-- Displacement from a bound of the velocity off finitely many times. -/
theorem displacement_of_speed {Z : ℝ → ℂ} {P E : ℝ → ℝ} {S : Set ℝ} {t₀ t₁ : ℝ} (hab : t₀ ≤ t₁)
    (hS : S.Finite) (hZ : ContinuousOn Z (Icc t₀ t₁)) (hP : ContinuousOn P (Icc t₀ t₁))
    (hPd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt P (E t) t)
    (hv : ∀ t ∈ Ioo t₀ t₁, t ∉ S → ∃ v, HasDerivAt Z v t ∧ ‖v‖ ≤ E t) :
    ‖Z t₀ - Z t₁‖ ≤ P t₁ - P t₀ := by
  set w := Z t₀ - Z t₁ with hw
  obtain ⟨u, hu, huw⟩ : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (u * w).re = ‖w‖ := by
    rcases eq_or_ne w 0 with h | h
    · exact ⟨0, by simp, by simp [h]⟩
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
      refine ⟨starRingEnd ℂ w / ‖w‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn]
      · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_div, Complex.ofReal_re]
        field_simp
  have h1 := compare_finite (f := fun t ↦ (u * Z t).re + P t) (c := 0) hS hab
    ((Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hZ)).add hP)
    fun t ht hn ↦ by
      obtain ⟨v, hv, hvE⟩ := hv t ht hn
      have h2 : HasDerivAt (fun t ↦ (u * Z t).re) ((u * v).re) t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hv.const_mul u)
      refine ⟨_, _, h2.add (hPd t ht), ?_, rfl, .of_forall fun _ ↦ le_rfl⟩
      have h3 : |(u * v).re| ≤ E t := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hvE
      linarith [(abs_le.mp h3).1]
  rw [zero_mul] at h1
  have h2 : (u * w).re = (u * Z t₀).re - (u * Z t₁).re := by rw [hw, mul_sub, Complex.sub_re]
  linarith

/-- A zero of the sum moves at most as fast as the logarithmic derivatives of the factors. -/
theorem pair_displacement {k K : ℝ} {g₁ g₂ : ℂ → ℂ → ℂ} {Z : ℝ → ℂ} {P E : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hk : 0 < k) (h₁ : Heat g₁ k 0 univ univ) (h₂ : Heat g₂ (-k) 0 univ univ) (hab : t₀ ≤ t₁)
    (hZ : ContinuousOn Z (Icc t₀ t₁)) (hZ0 : ∀ t ∈ Icc t₀ t₁, pair k g₁ g₂ t (Z t) = 0)
    (hP : ContinuousOn P (Icc t₀ t₁)) (hPd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt P (E t) t)
    (hE : ∀ t ∈ Icc t₀ t₁, E t ≤ k / 4)
    (hg₁ : ∀ t ∈ Icc t₀ t₁, g₁ t (Z t) ≠ 0 ∧ ‖logDeriv (g₁ t) (Z t)‖ ≤ E t ∧
      ‖deriv (logDeriv (g₁ t)) (Z t)‖ ≤ K * E t)
    (hg₂ : ∀ t ∈ Icc t₀ t₁, g₂ t (Z t) ≠ 0 ∧ ‖logDeriv (g₂ t) (Z t)‖ ≤ E t ∧
      ‖deriv (logDeriv (g₂ t)) (Z t)‖ ≤ K * E t) :
    ‖Z t₀ - Z t₁‖ ≤ (1 + K / k) * (P t₁ - P t₀) := by
  have hf := heat_pair h₁ h₂
  set f := pair k g₁ g₂ with hfdef
  -- the derivatives of the sum at the path
  have hder (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
      ‖deriv (deriv (f t)) (Z t) / (2 * deriv (f t) (Z t))‖ ≤ (1 + K / k) * E t ∧
        deriv (f t) (Z t) ≠ 0 := by
    obtain ⟨a1, a2, a3⟩ := hg₁ t ht
    obtain ⟨b1, b2, b3⟩ := hg₂ t ht
    have hs₁ := h₁.joint.space t (mem_univ _)
    have hs₂ := h₂.joint.space t (mem_univ _)
    have hA := (h₁.twist isOpen_univ).joint.space t (mem_univ _)
    have hB := (h₂.twist isOpen_univ).joint.space t (mem_univ _)
    have hA0 : twist k g₁ t (Z t) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) a1
    obtain ⟨r1, r2⟩ := ratio_at_zero isOpen_univ hA hB (mem_univ (Z t)) hA0 (hZ0 t ht)
    have t1 := logDeriv_twist isOpen_univ hs₁ k (mem_univ (Z t)) a1
    have t2 := logDeriv_twist isOpen_univ hs₂ (-k) (mem_univ (Z t)) b1
    have t1' : logDeriv (twist k g₁ t) (Z t) = k + logDeriv (g₁ t) (Z t) := t1.1
    have t1'' : deriv (logDeriv (twist k g₁ t)) (Z t) = deriv (logDeriv (g₁ t)) (Z t) := t1.2
    have t2' : logDeriv (twist (-k) g₂ t) (Z t) = -k + logDeriv (g₂ t) (Z t) := t2.1
    have t2'' : deriv (logDeriv (twist (-k) g₂ t)) (Z t) = deriv (logDeriv (g₂ t)) (Z t) := t2.2
    rw [t1', t2'] at r1
    rw [t1', t2', t1'', t2''] at r2
    have hsp := speed_bound hk (hE t ht) hA0 a2 b2 a3 b3 r1 r2
    refine ⟨hsp.trans (le_of_eq (by ring)), ?_⟩
    have h3 : deriv (f t) (Z t) = _ := r1
    rw [h3]
    refine mul_ne_zero hA0 fun h0 ↦ ?_
    have h4 : (2 * k : ℂ) = -(logDeriv (g₁ t) (Z t) - logDeriv (g₂ t) (Z t)) := by
      linear_combination h0
    have h5 : 2 * k ≤ E t + E t := by
      calc 2 * k = ‖(2 * k : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]; norm_num
        _ ≤ _ := by rw [h4, norm_neg]; exact (norm_sub_le _ _).trans (add_le_add a2 b2)
    linarith [hE t ht]
  -- a disc that contains the path
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hZ).isBounded.subset_closedBall (0 : ℂ)
  set ρ := max R 0 with hρ
  have hZρ (t : ℝ) (ht : t ∈ Icc t₀ t₁) : dist (Z t) 0 ≤ ρ :=
    (mem_closedBall.mp (hR (mem_image_of_mem Z ht))).trans (le_max_left _ _)
  have hfb : Heat f 0 (-((k : ℂ) ^ 2 / 2)) univ (ball 0 (ρ + 1)) :=
    hf.mono subset_rfl (subset_univ _)
  have hirr := finite_irregular (t₀ := t₀) (t₁ := t₁) (ρ₁ := ρ) hfb.joint isOpen_univ
    (le_max_right _ _) (fun _ _ ↦ trivial) fun t ht ↦
      exists_radius_of_ne (hfb.joint.space t trivial) (by linarith) (by
        by_contra! hcon
        have h1 : f t =ᶠ[𝓝 (Z t)] fun _ ↦ 0 :=
          eventually_of_mem (isOpen_ball.mem_nhds (by
            rw [mem_ball]; linarith [hZρ t ht])) hcon
        exact (hder t ht).2 (by rw [h1.deriv_eq, deriv_const]))
  have h1 := displacement_of_speed (P := fun t ↦ (1 + K / k) * P t)
    (E := fun t ↦ (1 + K / k) * E t) hab hirr hZ (continuousOn_const.mul hP)
    (fun t ht ↦ (hPd t ht).const_mul _) fun t ht hn ↦ by
      have htI := Ioo_subset_Icc_self ht
      have hreg : Regular f 0 ρ (ρ + 1) t := by
        by_contra hcon; exact hn ⟨htI, hcon⟩
      obtain ⟨-, hv⟩ := hfb.path_deriv isOpen_univ (le_max_right _ _) trivial hreg
        (hZ.continuousAt (Icc_mem_nhds ht.1 ht.2)) (hZρ t htI)
        (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hZ0 s hs)
      refine ⟨_, hv, ?_⟩
      rw [sub_zero, norm_neg]
      exact (hder t htI).1
  linarith

end MMSE.Bounded
