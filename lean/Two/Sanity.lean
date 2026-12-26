import Two.Final
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! **A test of the statement.** The error in the main theorem is the smallest mean squared error of
all estimators that use only the observation. Together with `MMSE.exists_input` (every compact law is
the law of an admissible input) and `MMSE.error_zero` (without signal the error is the variance) this
shows that the formal error is the intended one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MMSE.Article

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The conditional expectation is the best estimator among the functions of an observation `O`. -/
theorem least_error_of [IsFiniteMeasure P] {O : Ω → ℝ} (mO : Measurable O) (X2 : MemLp X 2 P)
    {h : ℝ → ℝ} (hh : Measurable h) (hh2 : MemLp (fun ω ↦ h (O ω)) 2 P) :
    ∫ ω, (X ω - P[X | MeasurableSpace.comap O inferInstance] ω) ^ 2 ∂P ≤
      ∫ ω, (X ω - h (O ω)) ^ 2 ∂P := by
  have hle : MeasurableSpace.comap O inferInstance ≤ _ := mO.comap_le
  have c2 : MemLp (P[X | MeasurableSpace.comap O inferInstance]) 2 P := X2.condExp
  have cm : StronglyMeasurable[MeasurableSpace.comap O inferInstance]
    (P[X | MeasurableSpace.comap O inferInstance]) := stronglyMeasurable_condExp
  have gm : StronglyMeasurable[MeasurableSpace.comap O inferInstance] (fun ω ↦ h (O ω)) :=
    (hh.comp (comap_measurable O)).stronglyMeasurable
  have h4 : P[P[X | MeasurableSpace.comap O inferInstance] | MeasurableSpace.comap O inferInstance] =
      P[X | MeasurableSpace.comap O inferInstance] :=
    condExp_of_stronglyMeasurable hle cm (c2.integrable one_le_two)
  have h3 := condExp_sub (X2.integrable one_le_two) (c2.integrable one_le_two)
    (MeasurableSpace.comap O inferInstance)
  rw [h4] at h3
  generalize P[X | MeasurableSpace.comap O inferInstance] = c at *
  have d2 : MemLp (c - fun ω ↦ h (O ω)) 2 P := c2.sub hh2
  have e2 : MemLp (X - c) 2 P := X2.sub c2
  have i1 : Integrable ((X - c) * (c - fun ω ↦ h (O ω))) P := e2.integrable_mul d2
  have cross : ∫ ω, ((X - c) * (c - fun ω ↦ h (O ω))) ω ∂P = 0 := by
    have h1 := condExp_mul_of_stronglyMeasurable_right (cm.sub gm) i1 (e2.integrable one_le_two)
    rw [← integral_condExp hle, integral_congr_ae (g := fun _ ↦ (0 : ℝ)), integral_zero]
    filter_upwards [h1, h3] with ω a1 a3
    rw [a1, Pi.mul_apply, a3, Pi.sub_apply, sub_self, zero_mul]
  have e (ω : Ω) : (X ω - h (O ω)) ^ 2 = (X ω - c ω) ^ 2 +
      2 * ((X - c) * (c - fun ω ↦ h (O ω))) ω + (c - fun ω ↦ h (O ω)) ω ^ 2 := by
    simp only [Pi.mul_apply, Pi.sub_apply]; ring
  have i2 : Integrable (fun ω ↦ (X ω - c ω) ^ 2) P := e2.integrable_sq
  have i3 : Integrable (fun ω ↦ (X ω - c ω) ^ 2 +
      2 * ((X - c) * (c - fun ω ↦ h (O ω))) ω) P := i2.add (i1.const_mul 2)
  rw [integral_congr_ae (Eventually.of_forall e), integral_add i3 d2.integrable_sq,
    integral_add i2 (i1.const_mul 2), integral_const_mul, cross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)

/-- **No estimator has a smaller error** than the one in the main theorem. -/
theorem least_error (hX : Measurable X) (hZ : Measurable Z) (hb : ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C)
    (s : ℝ) {h : ℝ → ℝ} (hh : Measurable h) (hh2 : MemLp (fun ω ↦ h (√s * X ω + Z ω)) 2 P) :
    ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P ≤
      ∫ ω, (X ω - h (√s * X ω + Z ω)) ^ 2 ∂P := by
  obtain ⟨C, hC⟩ := hb
  exact least_error_of (by fun_prop) (MemLp.of_bound hX.aestronglyMeasurable C hC) hh hh2

/-- **The error is attained**: the conditional expectation is a function of the observation. -/
theorem error_attained (hX : Measurable X) (hb : ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C) (s : ℝ) :
    ∃ h : ℝ → ℝ, Measurable h ∧ MemLp (fun ω ↦ h (√s * X ω + Z ω)) 2 P ∧
      ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P =
        ∫ ω, (X ω - h (√s * X ω + Z ω)) ^ 2 ∂P := by
  obtain ⟨C, hC⟩ := hb
  have h2 : MemLp (P[X | MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance]) 2 P :=
    (MemLp.of_bound hX.aestronglyMeasurable C hC).condExp
  obtain ⟨h, hh, he⟩ := (stronglyMeasurable_condExp (μ := P) (f := X)
    (m := MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance)).measurable.exists_eq_measurable_comp
  refine ⟨h, hh, ?_, ?_⟩
  · rw [he] at h2; exact h2
  · rw [he]; rfl

end MMSE.Article

#print axioms MMSE.Article.least_error
#print axioms MMSE.Article.error_attained
