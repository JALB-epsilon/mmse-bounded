import Bounded.BalancePoint
import Bounded.Start

/-! The hypothesis `initial` of `bounded_of_passages`, proved for a law with a balance point. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded.Tilt

set_option linter.unusedSectionVars false

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- The whole solution. -/
def whole (p n : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ := heat p T z + heat n T z

/-- Total variance at the balance point. -/
def spread (p n : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := var p a T + var n a T

/-- Distance to the balance point, measured by the larger coordinate. -/
def gap (z : ℝ → ℂ) (a : ℝ → ℝ) (T : ℝ) : ℝ := max |(z T).re - a T| |(z T).im|

theorem lawAt_reflect (a : ℝ → ℝ) (S : ℝ) :
    lawAt (n.map Neg.neg) (fun T ↦ -a T) S = (lawAt n a S).map Neg.neg := by
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  ext s hs
  rw [lawAt, tilted_apply' _ _ hs, Measure.map_apply measurable_neg hs,
    lawAt, tilted_apply' _ _ (measurable_neg hs), ← lintegral_indicator hs,
    ← lintegral_indicator (measurable_neg hs),
    hemb.lintegral_map]
  have e3 : ∫ x, exp (psi (fun T ↦ -a T) S x) ∂(n.map Neg.neg) = ∫ x, exp (psi a S x) ∂n := by
    rw [← mom_zero, ← mom_zero, mom_reflect]; simp
  rw [e3]
  refine lintegral_congr fun x ↦ ?_
  simp only [indicator, mem_preimage]
  have e4 : psi (fun T ↦ -a T) S (-x) = psi a S x := by unfold psi; ring
  rw [e4]
  rfl

namespace Balance

/-- The solution from the time `S`, in a frame that moves with the mean `d` of the two means. -/
theorem whole_eq (h : Balance p n K b a a') {S L : ℝ} (hS : b < S) (t : ℝ) (u : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ whole p n (S + t)
        ((a S - (mean p a (S + L) + mean n a (S + L)) / 2 * t : ℝ) + u) =
      c * both ((mean p a (S + L) - mean n a (S + L)) / 2)
        (cfactor (lawAt p a S) 1 ((mean p a (S + L) - mean n a (S + L)) / 2) (mean p a (S + L)))
        (cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) S) 1
          ((mean p a (S + L) - mean n a (S + L)) / 2)
          (mean (n.map Neg.neg) (fun T ↦ -a T) (S + L))) t u := by
  rw [mean_reflect, lawAt_reflect]
  generalize mean p a (S + L) = m
  generalize mean n a (S + L) = m'
  have h0 : mom p a 0 S ≠ 0 := (mom_zero_pos h.abs_right a S).ne'
  have e1 (ρ : Measure ℝ) : mom ρ a 0 S = ∫ x, exp (S * (x ^ 2 / 2) + a S * x) ∂ρ := mom_zero ρ a S
  have h1 := heat_split p n S (a S) ((m + m') / 2) ((m - m') / 2) t u (by rwa [← e1])
    (by rw [← e1, ← e1]; exact h.equal S hS)
  rw [← e1] at h1
  have e5 := factor_reflect (lawAt n a S) (-1) ((m - m') / 2) m' t u
  rw [neg_neg] at e5
  have e6 : (m + m') / 2 + (m - m') / 2 = m := by ring
  have e7 : (m + m') / 2 - (m - m') / 2 = m' := by ring
  rw [e6, e7] at h1
  have e8 : (Complex.exp (((m - m') / 2 : ℝ) * u) * factor (lawAt p a S) 1 ((m - m') / 2) m t u +
      Complex.exp (-(((m - m') / 2 : ℝ) * u)) * factor (lawAt n a S) (-1) ((m - m') / 2) m' t u) =
      both ((m - m') / 2) (cfactor (lawAt p a S) 1 ((m - m') / 2) m)
        (cfactor ((lawAt n a S).map Neg.neg) 1 ((m - m') / 2) (-m')) t u := by
    rw [both, refl, cfactor_ofReal, cfactor_ofReal, e5, neg_mul]
  exact ⟨_, mul_ne_zero (Complex.ofReal_ne_zero.mpr h0) (Complex.exp_ne_zero _),
    h1.trans (congrArg _ e8)⟩

/-- Sizes at late times. -/
theorem late (h : Balance p n K b a a') {η : ℝ} (hη : 0 < η) : ∃ T₁, b < T₁ ∧ ∀ T, T₁ ≤ T →
    |a' T| ≤ η ∧ |mean p a T - K| ≤ η ∧ |mean n a T + K| ≤ η := by
  have h1 := h.slow.eventually (Metric.closedBall_mem_nhds 0 hη)
  have h2 := h.mean_right.eventually (Metric.closedBall_mem_nhds K hη)
  have h3 := h.mean_left.eventually (Metric.closedBall_mem_nhds (-K) hη)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((h1.and (h2.and h3)).and (eventually_gt_atTop b))
  refine ⟨T₁, (hT₁ T₁ le_rfl).2, fun T hT ↦ ?_⟩
  obtain ⟨⟨h4, h5, h6⟩, -⟩ := hT₁ T hT
  rw [Real.dist_eq] at h4 h5 h6
  exact ⟨by simpa using h4, h5, by simpa using h6⟩

/-- The shift moves slowly. -/
theorem shift_le (h : Balance p n K b a a') {S t η : ℝ} (hS : b < S)
    (hη : ∀ T, S ≤ T → |a' T| ≤ η) (ht : 0 ≤ t) : |a (S + t) - a S| ≤ η * t := by
  have h1 := (convex_Icc S (S + t)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := a) (f' := a')
    (C := η) (fun x hx ↦ (h.shift x (hS.trans_le hx.1)).hasDerivWithinAt) (fun x hx ↦ hη x hx.1)
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith : S ≤ S + t))
  simpa [abs_of_nonneg ht] using h1

end Balance

end MMSE.Bounded.Tilt
