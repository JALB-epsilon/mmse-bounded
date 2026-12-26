import Two.Zero

/-! The zeros of a law are twice differentiable in time, with derivatives of the size of the
variances. Dominated rates, and the growth of the total mass. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- A continuous rate dominated by a summed rate is summed. -/
theorem Summed.of_le {f g : ℝ → ℝ} {T₀ : ℝ} (hg : Summed g T₀) (hf : ContinuousOn f (Ioi T₀))
    (h : ∀ T, T₀ < T → |f T| ≤ g T) : Summed f (T₀ + 1) := by
  obtain ⟨E, B, hE⟩ := hg
  set c := T₀ + 1 with hc
  have hc0 : T₀ < c := by linarith
  have hd (T : ℝ) (hT : T₀ < T) : HasDerivAt (fun T ↦ ∫ t in c..T, f t) (f T) T := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hf.continuousAt (Ioi_mem_nhds hT))
    · refine (hf.mono fun t ht ↦ ?_).intervalIntegrable
      exact (lt_min hc0 hT).trans_le ht.1
    · exact hf.stronglyMeasurableAtFilter isOpen_Ioi T hT
  have mono {s : ℝ} (hs : |s| ≤ 1) : MonotoneOn (fun T ↦ E T + s * ∫ t in c..T, f t) (Ioi T₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi T₀) (f' := fun T ↦ g T + s * f T)
      (fun T hT ↦ ((hE T hT).1.add ((hd T hT).const_mul s)).continuousAt.continuousWithinAt) ?_ ?_
    · intro T hT
      rw [interior_Ioi] at hT
      exact ((hE T hT).1.add ((hd T hT).const_mul s)).hasDerivWithinAt
    · intro T hT
      rw [interior_Ioi] at hT
      have h1 := h T hT
      have h2 : |s * f T| ≤ g T := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h1
      linarith [(abs_le.mp h2).1]
  refine ⟨fun T ↦ ∫ t in c..T, f t, 2 * B, fun T hT ↦ ⟨hd T (hc0.trans hT), ?_⟩⟩
  have hT0 : T₀ < T := hc0.trans hT
  have a1 := mono (s := 1) (by simp) hc0 hT0 hT.le
  have a2 := mono (s := -1) (by simp) hc0 hT0 hT.le
  simp only [intervalIntegral.integral_same, mul_zero, add_zero] at a1 a2
  have b1 := abs_le.mp (hE T hT0).2
  have b2 := abs_le.mp (hE c hc0).2
  rw [abs_le]
  constructor <;> linarith

variable {P : Measure ℝ} [IsProbabilityMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {z : ℝ → ℂ} {j : ℤ}
  {C₀ T₀ : ℝ}

/-- **Two derivatives of a zero.** -/
theorem speed (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a')
    (hz : Follows P a z j C₀ T₀) : ∃ (z' z'' : ℝ → ℂ) (C T₁ : ℝ), 0 ≤ C ∧ 2 ≤ T₁ ∧ T₀ ≤ T₁ ∧
      ContinuousOn z' (Ioi T₁) ∧ ContinuousOn z'' (Ioi T₁) ∧ ∀ T, T₁ < T →
        HasDerivAt z (z' T) T ∧ HasDerivAt z' (z'' T) T ∧
        ‖z' T + middle (posHalf P) (negHalf P) a T‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
        ‖z'' T‖ ≤ C * spread (posHalf P) (negHalf P) a T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  obtain ⟨C, S, hC, hS, m1⟩ := local_zero hP h hz
  choose! ω hω h1 h2 using m1
  set p := posHalf P with hp
  set n := negHalf P with hn
  let W : ℝ → ℂ → ℂ := fun T t ↦ line P a j T t + ω T t
  have hl (T : ℝ) (t : ℂ) : HasDerivAt (line P a j T) (-(middle p n a T : ℂ)) t := by
    unfold line
    refine ((((hasDerivAt_id t).const_mul (middle p n a T : ℂ)).const_sub (a T : ℂ)).add_const
      _).congr_deriv ?_
    ring
  have hW (T : ℝ) (hT : S < T) : DifferentiableOn ℂ (W T) (ball 0 1) := fun t ht ↦
    (hl T t).differentiableAt.differentiableWithinAt.add (hω T hT.le t ht)
  have he (T : ℝ) (hT : S < T) (t : ℝ) (ht : |t| < 1) : W T t = z (T + t) := h2 T hT.le t ht
  obtain ⟨g1, g2⟩ := germ hW he
  have hdW (T : ℝ) (hT : S < T) (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :
      deriv (W T) t = -(middle p n a T : ℂ) + deriv (ω T) t :=
    ((hl T t).add ((hω T hT.le).differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt).deriv
  have hW' (T : ℝ) (hT : S + 1 < T) : DifferentiableOn ℂ (deriv (W T)) (ball 0 1) :=
    (hW T (by linarith)).deriv isOpen_ball
  have he' (T : ℝ) (hT : S + 1 < T) (t : ℝ) (ht : |t| < 1) :
      deriv (W T) t = deriv (W (T + t)) 0 := by
    have ht' := abs_lt.mp ht
    exact (germ_at hW he T (by linarith) t ht).unique (g1 (T + t) (by linarith))
  obtain ⟨g3, g4⟩ := germ (w := fun T ↦ deriv (W T) 0) hW' he'
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- bounds of the derivatives of `ω`
  have b1 (T : ℝ) (hT : S < T) (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (1 / 2)) :
      ‖deriv (ω T) t‖ ≤ 4 * (C * spread p n a T) := by
    have hs : closedBall t (1 / 4) ⊆ ball 0 1 := by
      refine (closedBall_subset_closedBall' (ε₂ := 3 / 4) ?_).trans (closedBall_subset_ball (by norm_num))
      have := mem_closedBall.mp ht
      linarith
    have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := t) (R := 1 / 4)
      (C := C * spread p n a T) (by norm_num) (((hω T hT.le).mono hs).diffContOnCl_ball le_rfl)
      fun s hs' ↦ (h1 T hT.le s (hs (sphere_subset_closedBall hs'))).1
    linarith
  refine ⟨fun T ↦ deriv (W T) 0, fun T ↦ deriv (deriv (W T)) 0, 8 * C, max (S + 1) (max 2 T₀),
    by positivity, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),
    g2.mono fun T hT ↦ ?_, g4.mono fun T hT ↦ show S + 1 < T from (le_max_left _ _).trans_lt hT, fun T hT ↦ ?_⟩
  · have : S + 1 < T := (le_max_left _ _).trans_lt hT
    exact (show S < T by linarith)
  have hT1 : S + 1 < T := (le_max_left _ _).trans_lt hT
  have hT0 : S < T := by linarith
  have hv : 0 ≤ C * spread p n a T := mul_nonneg hC (h.spread_nonneg T)
  refine ⟨g1 T hT0, g3 T hT1, ?_, ?_⟩
  · beta_reduce
    rw [hdW T hT0 0 z0]
    have e : -(middle p n a T : ℂ) + deriv (ω T) 0 + middle p n a T = deriv (ω T) 0 := by ring
    rw [e]
    linarith [b1 T hT0 0 (mem_closedBall_self (by norm_num))]
  · have hs : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2)
      (C := 4 * (C * spread p n a T)) (f := fun t ↦ deriv (W T) t + middle p n a T) (by norm_num)
      ((((hW' T hT1).add_const _).mono hs).diffContOnCl_ball le_rfl) fun s hs' ↦ by
        have hs1 := sphere_subset_closedBall hs'
        have e : -(middle p n a T : ℂ) + deriv (ω T) s + middle p n a T = deriv (ω T) s := by ring
        beta_reduce
        rw [hdW T hT0 s (hs hs1), e]
        exact b1 T hT0 s hs1
    rw [deriv_add_const] at h3
    linarith

theorem half_sum {α β : ℝ} (_ : 0 ≤ α) (h2 : 0 ≤ β) : α / 2 + (α + β) / 2 ≤ 1 * (α + β) := by
  linarith

/-- The growth of the total mass. -/
theorem mass_rate (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a') : ∃ C T₁, 0 ≤ C ∧
    1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → 0 < mom (posHalf P) a 0 T ∧ ∃ l',
      HasDerivAt (fun T ↦ Real.log (mom (posHalf P) a 0 T)) l' T ∧
      |l' - (halfGap (posHalf P) (negHalf P) a T ^ 2 - middle (posHalf P) (negHalf P) a T ^ 2) / 2| ≤
        C * spread (posHalf P) (negHalf P) a T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := h.pos
  set p := posHalf P with hp
  set n := negHalf P with hn
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  refine ⟨1, max T₁ 1, zero_le_one, le_max_right _ _, fun T hT ↦ ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hb : 0 < T := hT₁.trans_le hT1
  obtain ⟨l1, l2, l3⟩ := hl T hT1
  have hS := mom_zero_pos h.abs_right a T
  refine ⟨hS, _, (hasDerivAt_mom h.abs_right h.shift h.cont 0 hb).log hS.ne', ?_⟩
  have hvel := h.abs_velocity hb (by
    have l2 := abs_le.mp l2
    have l3 := abs_le.mp l3
    linarith)
  have hm : |mean p a T| ≤ K := abs_mean_le h.abs_right a T
  have hv1 : 0 ≤ var p a T := var_nonneg h.abs_right a T
  have hv2 : 0 ≤ var n a T := var_nonneg h.abs_left a T
  have e0 : spread p n a T = var p a T + var n a T := rfl
  have e2 : mom p a 2 T / mom p a 0 T = var p a T + mean p a T ^ 2 := by
    rw [var, mean]; ring
  have e1 : (mom p a (0 + 2) T / 2 + a' T * mom p a (0 + 1) T) / mom p a 0 T =
      (var p a T + mean p a T ^ 2) / 2 + a' T * mean p a T := by
    rw [← e2, mean]; simp only [zero_add]; ring
  rw [e1]
  set x := a' T + (mean p a T + mean n a T) / 2 with hx
  have e3 : (var p a T + mean p a T ^ 2) / 2 + a' T * mean p a T -
      (halfGap p n a T ^ 2 - middle p n a T ^ 2) / 2 = var p a T / 2 + x * mean p a T := by
    rw [hx, halfGap, middle]; ring
  have h4 : |x * mean p a T| ≤ 1 / (2 * K) * (var p a T + var n a T) * K := by
    rw [abs_mul]; exact mul_le_mul hvel hm (abs_nonneg _) (by positivity)
  have h5 : 1 / (2 * K) * (var p a T + var n a T) * K = (var p a T + var n a T) / 2 := by
    field_simp
  have h6 := h4.trans_eq h5
  have h7 : |var p a T / 2| = var p a T / 2 := abs_of_nonneg (by positivity)
  rw [e3, e0]
  refine (abs_add_le _ _).trans ((add_le_add h7.le h6).trans ?_)
  exact half_sum hv1 hv2

end MMSE.Two
