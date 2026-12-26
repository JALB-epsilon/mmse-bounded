import Bounded.SizeBoth
import Bounded.BoxHeat
import Bounded.InitialProof

/-! The estimate `box` of the passage argument for every law with a balance point. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded.Tilt

theorem heat_real_pos (p : Measure ℝ) [IsFiniteMeasure p] [NeZero p] {K : ℝ}
    (hK : ∀ᵐ x ∂p, |x| ≤ K) (T y : ℝ) : ∃ r : ℝ, 0 < r ∧ heat p T y = r := by
  refine ⟨mom p (fun _ ↦ y) 0 T, mom_zero_pos hK _ _, ?_⟩
  rw [mom_zero, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.ofReal_exp, psi]
  push_cast
  rfl

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- The solution is not identically zero at any time. -/
theorem exists_whole_ne (h : Balance p n K b a a') (T : ℝ) (y : ℝ) : whole p n T y ≠ 0 := by
  obtain ⟨r, hr, e1⟩ := heat_real_pos p h.abs_right T y
  obtain ⟨r', hr', e2⟩ := heat_real_pos n h.abs_left T y
  rw [whole, e1, e2, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  positivity

/-- One application of the interval estimate at the time `T`, with an auxiliary size `M`. -/
theorem box_step (h : Balance p n K b a a') {H C c η : ℝ} (hH : 4 ≤ H)
    (hbox : ∀ (g₁ g₂ : ℂ → ℂ → ℂ) (k T D M : ℝ) (Z : ℝ → ℂ), K / 2 ≤ k → k ≤ 2 * K → 1 ≤ D →
      0 < M → M * log (2 + D) ≤ c * D → Heat g₁ k 0 univ univ → Heat g₂ (-k) 0 univ univ →
      (∀ t ∈ Icc (T - H * D) (T + H * D), ∀ z ∈ ball (0 : ℂ) (H * D),
        ‖g₁ t z‖ ≤ exp M ∧ ‖g₂ t z‖ ≤ exp M) →
      (∀ t ∈ Icc (T - H * D) (T + H * D), (∃ w ∈ closedBall (0 : ℂ) D, exp (-M) ≤ ‖g₁ t w‖) ∧
        ∃ w ∈ closedBall (0 : ℂ) D, exp (-M) ≤ ‖g₂ t w‖) →
      (∀ t ∈ Icc (T - 3 * D) T, ∃ z, pair k g₁ g₂ t z ≠ 0) →
      ContinuousOn Z (Icc (T - 3 * D) T) →
      (∀ t ∈ Icc (T - 3 * D) T, pair k g₁ g₂ t (Z t) = 0) →
      (∀ t ∈ Icc (T - 3 * D) T, ‖Z t‖ ≤ η * D) →
      ∀ s ∈ Icc (T - D) T, ‖Z s - Z T‖ ≤ C * (M * log (2 + D)))
    {z : ℝ → ℂ} {T D q ρ M : ℝ} (hD : 1 ≤ D) (hq : q = (1 + 4 / K) * (H * D))
    (hT : b < T - q - 1)
    (hlate : ∀ s, T - q - 1 ≤ s → |a' s| ≤ min (K / 8) (η / 12) ∧
      |mean p a s - K| ≤ min (K / 8) (η / 12) ∧ |mean n a s + K| ≤ min (K / 8) (η / 12))
    (hz : ContinuousOn z (Icc (T - 3 * D) T)) (hz0 : ∀ s ∈ Icc (T - 3 * D) T, whole p n s (z s) = 0)
    (hρ : 8 * ρ ≤ η * D) (hgap : ∀ s ∈ Icc (T - 3 * D) T, gap z a s ≤ 2 * ρ)
    (hM : twoCost K (K / 8) * (q * ∫ s in (T - q - 1)..(T + q), spread p n a s) < M)
    (hM0 : 0 < M) (hMD : M * log (2 + D) ≤ c * D) :
    ∀ s ∈ Icc (T - D) T, |gap z a s - gap z a T| ≤ C * (M * log (2 + D)) +
      (1 / (2 * K) + (K + K / 8)) * (q * ∫ s in (T - q - 1)..(T + q), spread p n a s) := by
  have hK := h.pos
  have hD0 : 0 < D := by linarith
  have hHD : 4 * D ≤ H * D := mul_le_mul_of_nonneg_right hH hD0.le
  have hqH : H * D ≤ q := by
    rw [hq]; exact le_mul_of_one_le_left (by linarith) (by
      have : 0 < 4 / K := by positivity
      linarith)
  have hq1 : 1 ≤ q := by linarith
  have hTT := hlate T (by linarith)
  have hl8 (s : ℝ) (hs : T - q - 1 ≤ s) : |a' s| ≤ K / 8 ∧ |mean p a s - K| ≤ K / 8 ∧
      |mean n a s + K| ≤ K / 8 :=
    ⟨(hlate s hs).1.trans (min_le_left _ _), (hlate s hs).2.1.trans (min_le_left _ _),
      (hlate s hs).2.2.trans (min_le_left _ _)⟩
  have hA : ∀ s ∈ Icc (T - q - 1) (T + q), |a' s| ≤ K / 8 ∧ K ≤ mean p a s - mean n a s :=
    fun s hs ↦ by
      obtain ⟨l1, l2, l3⟩ := hl8 s hs.1
      refine ⟨l1, ?_⟩
      linarith [(abs_le.mp l2).1, (abs_le.mp l3).2]
  obtain ⟨-, m1, m2⟩ := hl8 T (by linarith)
  have m1' := abs_le.mp m1
  have m2' := abs_le.mp m2
  set k := (mean p a T - mean n a T) / 2 with hk
  set d := (mean p a T + mean n a T) / 2 with hd
  have hdη : |d| ≤ η / 12 := by
    have l2 := abs_le.mp (hTT.2.1.trans (min_le_right _ _))
    have l3 := abs_le.mp (hTT.2.2.trans (min_le_right _ _))
    rw [abs_le]; constructor <;> linarith [l2.1, l2.2, l3.1, l3.2]
  set I := ∫ s in (T - q - 1)..(T + q), spread p n a s with hI
  set g : ℂ → ℂ → ℂ := cfactor (lawAt p a T) 1 k (mean p a T) with hg
  set G : ℂ → ℂ → ℂ := cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 k
    (mean (n.map Neg.neg) (fun T ↦ -a T) T) with hG
  have hpp := lawAt_prob h.abs_right a T
  have := neZero_neg n
  have hpn := lawAt_prob h.reflect.abs_right (fun T ↦ -a T) T
  have hheat₁ : Heat g k 0 univ univ := by
    have := heat_cfactor (lawAt_ae h.abs_right a T) 1 k (mean p a T)
    rwa [one_mul] at this
  have hheat₂ : Heat (refl G) (-k) 0 univ univ := by
    have := (heat_cfactor (lawAt_ae h.reflect.abs_right (fun T ↦ -a T) T) 1 k
      (mean (n.map Neg.neg) (fun T ↦ -a T) T)).reflect
    rwa [one_mul] at this
  have hsize {t : ℝ} {u : ℂ} (ht : |t| ≤ H * D) (hu : ‖u‖ ≤ H * D) :
      ‖u‖ + K / 4 * |t| ≤ K / 4 * q := by
    have e1 : K / 4 * q = K / 4 * (H * D) + H * D := by rw [hq]; field_simp
    rw [e1]
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ K / 4 by positivity)]
  have hr {t : ℝ} {u : ℂ} (ht : |t| ≤ H * D) (hu : ‖u‖ ≤ H * D) :
      ‖g t u‖ ≤ exp (twoCost K (K / 8) * (q * I)) ∧
        exp (-(twoCost K (K / 8) * (q * I))) ≤ ‖g t 0‖ :=
    h.size_right hq1 hT hA (κ := K / 4) (by positivity) (by linarith) (hsize ht hu)
  have hl {t : ℝ} {u : ℂ} (ht : |t| ≤ H * D) (hu : ‖u‖ ≤ H * D) :
      ‖G t u‖ ≤ exp (twoCost K (K / 8) * (q * I)) ∧
        exp (-(twoCost K (K / 8) * (q * I))) ≤ ‖G t 0‖ :=
    h.size_left hq1 hT hA (κ := K / 4) (by positivity) (by linarith) (hsize ht hu)
  have hZ1 : ∀ t : ℝ, ∀ u : ℂ, ∃ e : ℂ, e ≠ 0 ∧
      whole p n (T + t) ((a T - d * t : ℝ) + u) = e * pair k g (refl G) t u := fun t u ↦ by
    have := h.whole_eq (S := T) (L := 0) (by linarith) t u
    rw [add_zero] at this
    exact this
  let Z : ℝ → ℂ := fun t ↦ z (T + t) - ((a T - d * t : ℝ) : ℂ)
  have hTt {t : ℝ} (ht : t ∈ Icc (0 - 3 * D) 0) : T + t ∈ Icc (T - 3 * D) T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hframe {t : ℝ} (ht : t ∈ Icc (0 - 3 * D) 0) :
      |(Z t).re - ((z (T + t)).re - a (T + t))| ≤ η * D / 2 := by
    have e0 : 0 ≤ -t := by linarith [ht.2]
    have e1 := h.shift_le (S := T + t) (t := -t) (η := η / 12) (by linarith [ht.1])
      (fun s hs ↦ (hlate s (by linarith [ht.1])).1.trans (min_le_right _ _)) e0
    rw [add_neg_cancel_right] at e1
    have e2 : |d * t| ≤ η / 12 * -t := by
      rw [abs_mul, abs_of_nonpos ht.2]; exact mul_le_mul_of_nonneg_right hdη e0
    have e3 : (Z t).re - ((z (T + t)).re - a (T + t)) = -(a T - a (T + t)) + d * t := by
      simp only [Z, Complex.sub_re, Complex.ofReal_re]; ring
    have e4 : η / 12 * -t ≤ η / 12 * (3 * D) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) ((abs_nonneg _).trans hdη)
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have hZim (t : ℝ) : (Z t).im = (z (T + t)).im := by
    simp only [Z, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have habs {t : ℝ} (ht : t ∈ Icc (0 - H * D) (0 + H * D)) : |t| ≤ H * D := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hmain := hbox g (refl G) k 0 D M Z (by linarith) (by linarith) hD hM0 hMD hheat₁ hheat₂
    (fun t ht u hu ↦ by
      have hu' := (mem_ball_zero_iff.mp hu).le
      refine ⟨(hr (habs ht) hu').1.trans (exp_le_exp.mpr hM.le), ?_⟩
      exact (hl (u := -u) (habs ht) (by rwa [norm_neg])).1.trans (exp_le_exp.mpr hM.le))
    (fun t ht ↦ by
      have h0 : ‖(0 : ℂ)‖ ≤ H * D := by rw [norm_zero]; linarith
      refine ⟨⟨0, by simp [hD0.le], ?_⟩, ⟨0, by simp [hD0.le], ?_⟩⟩
      · exact (exp_le_exp.mpr (neg_le_neg hM.le)).trans (hr (habs ht) h0).2
      · rw [refl, neg_zero]
        exact (exp_le_exp.mpr (neg_le_neg hM.le)).trans (hl (habs ht) h0).2)
    (fun t _ ↦ by
      obtain ⟨e, he, hw⟩ := hZ1 t (-((a T - d * t : ℝ) : ℂ))
      refine ⟨-((a T - d * t : ℝ) : ℂ), fun h0 ↦ h.exists_whole_ne (T + t) 0 ?_⟩
      rw [h0, mul_zero, add_neg_cancel] at hw
      rwa [Complex.ofReal_zero])
    ((hz.comp (by fun_prop) fun t ht ↦ hTt ht).sub (by fun_prop))
    (fun t ht ↦ by
      obtain ⟨e, he, hw⟩ := hZ1 t (Z t)
      rw [show ((a T - d * t : ℝ) : ℂ) + Z t = z (T + t) by simp only [Z]; ring,
        hz0 _ (hTt ht)] at hw
      exact (mul_eq_zero.mp hw.symm).resolve_left he)
    (fun t ht ↦ by
      obtain ⟨g1, g2⟩ := max_le_iff.mp (hgap _ (hTt ht))
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hZim]
      have e1 : |(Z t).re| ≤ η * D / 2 + 2 * ρ := by
        calc _ = |((Z t).re - ((z (T + t)).re - a (T + t))) + ((z (T + t)).re - a (T + t))| := by
              congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hframe ht) g1)
      linarith)
  intro s hs
  have hs' : s - T ∈ Icc (0 - D) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e1 := hmain (s - T) hs'
  have e2 := h.shift_change hq1 hT hA (t := s - T) (by
    rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2])
  rw [add_sub_cancel] at e2
  have e3 : (Z (s - T) - Z 0).re - (a s - a T + d * (s - T)) =
      ((z s).re - a s) - ((z T).re - a T) := by
    simp only [Z, Complex.sub_re, Complex.ofReal_re, add_sub_cancel, add_zero]; ring
  have e4 : (Z (s - T) - Z 0).im = (z s).im - (z T).im := by
    rw [Complex.sub_im, hZim, hZim, add_sub_cancel, add_zero]
  have hnn := (abs_nonneg _).trans e2
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← e3]
    exact (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans e1) e2)
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← e4]
    linarith [(Complex.abs_im_le_norm (Z (s - T) - Z 0)).trans e1]

end Balance

end MMSE.Bounded.Tilt
