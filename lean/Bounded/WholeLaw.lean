import Bounded.BoxFinal
import Bounded.PointBalance

/-! The distance of a zero from the balance point, for a law on an interval. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ENNReal

namespace MMSE.Bounded.Tilt

/-- A finite law whose support has the end points `K` and `-K`. -/
structure Ends (ρ : Measure ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ᵐ x ∂ρ, |x| ≤ K
  end_right : ∀ c < K, 0 < ρ (Ioi c)
  end_left : ∀ c < K, 0 < ρ (Iio (-c))

/-- The positive half, with half of the mass at zero. -/
def posHalf (ρ : Measure ℝ) : Measure ℝ := ρ.restrict (Ioi 0) + (2⁻¹ : ℝ≥0∞) • ρ.restrict {0}

/-- The negative half, with half of the mass at zero. -/
def negHalf (ρ : Measure ℝ) : Measure ℝ := ρ.restrict (Iio 0) + (2⁻¹ : ℝ≥0∞) • ρ.restrict {0}

variable {ρ : Measure ℝ} {K : ℝ}

theorem half_add_half (ρ : Measure ℝ) : posHalf ρ + negHalf ρ = ρ := by
  have h1 : posHalf ρ + negHalf ρ = ρ.restrict (Ioi 0) + (ρ.restrict (Iio 0) + ρ.restrict {0}) := by
    have h2 : (2⁻¹ : ℝ≥0∞) • ρ.restrict {0} + (2⁻¹ : ℝ≥0∞) • ρ.restrict {0} = ρ.restrict {0} := by
      rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    rw [posHalf, negHalf]
    calc _ = ρ.restrict (Ioi 0) + (ρ.restrict (Iio 0) +
          ((2⁻¹ : ℝ≥0∞) • ρ.restrict {0} + (2⁻¹ : ℝ≥0∞) • ρ.restrict {0})) := by abel
      _ = _ := by rw [h2]
  have h3 : ρ.restrict (Iio 0) + ρ.restrict {0} = ρ.restrict (Iic 0) := by
    rw [← Measure.restrict_union (by simp) (measurableSet_singleton 0), Iio_union_right]
  have h4 : ρ.restrict (Ioi 0) + ρ.restrict (Iic 0) = ρ := by
    have := Measure.restrict_add_restrict_compl (μ := ρ) (measurableSet_Ioi (a := (0 : ℝ)))
    rwa [compl_Ioi] at this
  rw [h1, h3, h4]

instance [IsFiniteMeasure ρ] : IsFiniteMeasure (posHalf ρ) := by
  have h : posHalf ρ ≤ ρ := by
    conv_rhs => rw [← half_add_half ρ]
    exact Measure.le_add_right le_rfl
  exact isFiniteMeasure_of_le ρ h

instance [IsFiniteMeasure ρ] : IsFiniteMeasure (negHalf ρ) := by
  have h : negHalf ρ ≤ ρ := by
    conv_rhs => rw [← half_add_half ρ]
    exact Measure.le_add_left le_rfl
  exact isFiniteMeasure_of_le ρ h

theorem Ends.halves (h : Ends ρ K) : Halves (posHalf ρ) (negHalf ρ) K where
  pos := h.pos
  right := by
    rw [posHalf, ae_add_measure_iff]
    constructor
    · filter_upwards [ae_restrict_of_ae h.bound, ae_restrict_mem measurableSet_Ioi] with x hx h0
      exact ⟨le_of_lt h0, (abs_le.mp hx).2⟩
    · refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ))] with x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨le_rfl, h.pos.le⟩
  left := by
    rw [negHalf, ae_add_measure_iff]
    constructor
    · filter_upwards [ae_restrict_of_ae h.bound, ae_restrict_mem measurableSet_Iio] with x hx h0
      exact ⟨(abs_le.mp hx).1, le_of_lt h0⟩
    · refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ))] with x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨by linarith [h.pos], le_rfl⟩
  end_right c hc := by
    have h1 := h.end_right (max c 0) (max_lt hc h.pos)
    have h2 : ρ (Ioi (max c 0)) ≤ posHalf ρ (Ioi c) := by
      rw [posHalf, Measure.add_apply]
      refine le_add_right ?_
      rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi]
    exact h1.trans_le h2
  end_left c hc := by
    have h1 := h.end_left (max c 0) (max_lt hc h.pos)
    have h2 : ρ (Iio (-max c 0)) ≤ negHalf ρ (Iio (-c)) := by
      rw [negHalf, Measure.add_apply]
      refine le_add_right ?_
      rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Iio]
      refine measure_mono (Iio_subset_Iio (le_min ?_ ?_))
      · exact neg_le_neg (le_max_left _ _)
      · linarith [le_max_right c 0]
    exact h1.trans_le h2

theorem whole_half [IsFiniteMeasure ρ] (h : Ends ρ K) (T : ℝ) (z : ℂ) :
    whole (posHalf ρ) (negHalf ρ) T z = heat ρ T z := by
  have hi {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ K) :
      Integrable (fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x)) μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (f := fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x)) (by fun_prop)
    refine Integrable.of_bound (by fun_prop) C ?_
    filter_upwards [hμ] with x hx using hC x (abs_le.mp hx)
  rw [whole, heat, heat, ← integral_add_measure (hi h.halves.abs_right) (hi h.halves.abs_left),
    half_add_half]
  rfl

/-- **Distance to the balance point.** For a law on `[-K, K]` with both end points in the
support, every continuous zero of `∫ exp (T x ^ 2 / 2 + z x) dρ(x)` stays at bounded distance
from the balance point. -/
theorem Ends.zero_bounded [IsFiniteMeasure ρ] (h : Ends ρ K) :
    ∃ a a' : ℝ → ℝ, Balance (posHalf ρ) (negHalf ρ) K 0 a a' ∧
      ∀ (z : ℝ → ℂ) (T₀ : ℝ), ContinuousOn z (Ici T₀) → (∀ T, T₀ ≤ T → heat ρ T (z T) = 0) →
        ∃ B T₁, ∀ T, T₁ ≤ T → |(z T).re - a T| ≤ B ∧ |(z T).im| ≤ B := by
  have := h.halves.neZero_right
  have := h.halves.neZero_left
  obtain ⟨a, a', hb, -⟩ := h.halves.exists_balance 0
  refine ⟨a, a', hb, fun z T₀ hz hz0 ↦ ?_⟩
  obtain ⟨T₂, hT₂, hint⟩ := hb.integrable_spread
  obtain ⟨B, hB⟩ := hb.zero_bounded hz (fun T hT ↦ by rw [whole_half h]; exact hz0 T hT) hT₂ hint
  exact ⟨B, max T₀ T₂, fun T hT ↦ max_le_iff.mp
    (hB T ((le_max_left _ _).trans hT) ((le_max_right _ _).trans hT))⟩

end MMSE.Bounded.Tilt
