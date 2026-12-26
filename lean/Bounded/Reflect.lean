import Bounded.Later

/-! The bounds for a law on `[-K, 0]`, by reflection. -/

noncomputable section
open MeasureTheory Real Set Filter

namespace MMSE.Bounded.Tilt

variable {μ : Measure ℝ} {K b : ℝ} {α α' : ℝ → ℝ}

theorem integral_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure ℝ)
    (f : ℝ → E) : ∫ x, f x ∂(μ.map Neg.neg) = ∫ x, f (-x) ∂μ :=
  (Homeomorph.neg ℝ).measurableEmbedding.integral_map f

theorem mom_reflect (μ : Measure ℝ) (α : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    mom (μ.map Neg.neg) (fun s ↦ -α s) j t = (-1) ^ j * mom μ α j t := by
  rw [mom, mom, integral_reflect, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [psi, neg_pow x j]
  rw [mul_assoc]
  congr 3
  ring

theorem mean_reflect (μ : Measure ℝ) (α : ℝ → ℝ) (t : ℝ) :
    mean (μ.map Neg.neg) (fun s ↦ -α s) t = -mean μ α t := by
  rw [mean, mean, mom_reflect, mom_reflect]
  ring

theorem var_reflect (μ : Measure ℝ) (α : ℝ → ℝ) (t : ℝ) :
    var (μ.map Neg.neg) (fun s ↦ -α s) t = var μ α t := by
  rw [var, var, mean_reflect, mom_reflect, mom_reflect]
  ring

theorem factor_reflect (μ : Measure ℝ) (σ k m t : ℝ) (u : ℂ) :
    factor μ σ k m t u = factor (μ.map Neg.neg) (-σ) k (-m) t (-u) := by
  rw [factor, factor, integral_reflect]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  push_cast
  ring

theorem ae_reflect {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) (h : ∀ᵐ x ∂μ, p (-x)) :
    ∀ᵐ x ∂(μ.map Neg.neg), p x :=
  (ae_map_iff measurable_neg.aemeasurable hp).mpr h

variable [IsProbabilityMeasure μ]

/-- Upper bound for the left half, in a half plane that extends to the right. -/
theorem norm_factor_left_le (hμ : ∀ᵐ x ∂μ, -K ≤ x ∧ x ≤ 0) (hb : b < 0)
    (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b)) (h00 : α 0 = 0)
    {A h k c U T t : ℝ} {u : ℂ} (hh : 2 ≤ h) (hA : ∀ t ∈ Icc 0 h, |α' t| ≤ A)
    (hk : c - mean μ α h / 2 ≤ k) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hu : u.re ≤ c * t) (huU : -U ≤ u.re) (hlarge : U + T * (k + K) ≤ h * (-mean μ α h - A)) :
    ‖factor μ (-1) k (mean μ α h) t u‖
      ≤ exp (cost K A * (1 + ∫ s in (0 : ℝ)..h, s * var μ α s)) := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  have h1 := norm_factor_le (μ := μ.map Neg.neg) (K := K) (α := fun s ↦ -α s)
    (α' := fun s ↦ -α' s) (k := k) (c := c) (U := U) (T := T) (t := t) (u := -u)
    (ae_reflect (measurableSet_Icc (a := (0 : ℝ)) (b := K)) (by
      filter_upwards [hμ] with x hx
      constructor <;> linarith [hx.1, hx.2])) hb (fun t ht ↦ (hα t ht).neg) hα'.neg
    (by simp only [h00, neg_zero]) hh (fun t ht ↦ by rw [abs_neg]; exact hA t ht)
    (by rw [mean_reflect]; linarith) hc ht0 htT (by rw [Complex.neg_re]; linarith)
    (by rw [Complex.neg_re]; linarith) (by rw [mean_reflect]; exact hlarge)
  simp only [mean_reflect, var_reflect] at h1
  rwa [factor_reflect, neg_neg]

/-- The factor of the right half is exponentially small on the left side. -/
theorem norm_opposite_left_le (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K) {k m t : ℝ} {u : ℂ}
    (hu : u.re ≤ 0) :
    ‖Complex.exp (2 * k * u) * factor μ 1 k m t u‖
      ≤ exp ((2 * k - m) * u.re) * ‖factor μ 1 k m t 0‖ := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  have h1 := norm_opposite_le (μ := μ.map Neg.neg) (K := K) (k := k) (m := -m) (t := t) (u := -u)
    (ae_reflect (measurableSet_Icc (a := -K) (b := (0 : ℝ))) (by
      filter_upwards [hμ] with x hx
      constructor <;> linarith [hx.1, hx.2])) (by rw [Complex.neg_re]; linarith)
  rw [factor_reflect μ 1 k m t u, factor_reflect μ 1 k m t 0, neg_zero]
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · congr 3; ring
  · congr 2; rw [Complex.neg_re]; ring

end MMSE.Bounded.Tilt
