import Bounded.Initial

/-! The estimate `initial` for the first part of a passage. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded.Tilt

set_option linter.unusedSectionVars false

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

theorem one_le_cost {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) : 1 ≤ cost K B := by
  have : 1 ≤ exp (2 * K * (K + B) + K ^ 2) := one_le_exp (by positivity)
  unfold cost
  nlinarith [sq_nonneg (K + B)]

/-- The smallness of the cost at the scale `2 ρ`. -/
theorem cost_small {C D ρ X : ℝ} (hC : 0 < C) (hD : 0 < D) (hρ : exp 2 ≤ ρ) (hX : 0 ≤ X)
    (h : X * (log ρ * log (log ρ)) < 1 / (2 * C * D)) :
    C * (D * (ρ * X) * log (2 * ρ) * log (log (2 * ρ))) ≤ 2 * ρ := by
  have hρ2 : 2 ≤ ρ := le_trans (by linarith [add_one_le_exp (2 : ℝ)]) hρ
  have hρ0 : 0 < ρ := by linarith
  have hl : 2 ≤ log ρ := by rwa [le_log_iff_exp_le hρ0]
  have hl0 : 0 < log ρ := by linarith
  have h1 : log (2 * ρ) ≤ 2 * log ρ := by
    rw [log_mul (by norm_num) hρ0.ne']
    linarith [log_le_log (by norm_num) hρ2]
  have h1' : 1 ≤ log (2 * ρ) := by
    have : log ρ ≤ log (2 * ρ) := log_le_log hρ0 (by linarith)
    linarith
  have h2 : log (log (2 * ρ)) ≤ 2 * log (log ρ) := by
    refine (log_le_log (by linarith) h1).trans ?_
    rw [log_mul (by norm_num) hl0.ne']
    linarith [log_le_log (by norm_num) hl]
  have h3 : 0 ≤ log (log ρ) := log_nonneg (by linarith)
  have h4 : log (2 * ρ) * log (log (2 * ρ)) ≤ 2 * log ρ * (2 * log (log ρ)) :=
    mul_le_mul h1 h2 (log_nonneg h1') (by linarith)
  calc _ = C * D * ρ * X * (log (2 * ρ) * log (log (2 * ρ))) := by ring
    _ ≤ C * D * ρ * X * (2 * log ρ * (2 * log (log ρ))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 * (C * D * ρ) * (X * (log ρ * log (log ρ))) := by ring
    _ ≤ 4 * (C * D * ρ) * (1 / (2 * C * D)) := mul_le_mul_of_nonneg_left h.le (by positivity)
    _ = _ := by field_simp; ring

namespace Balance

theorem continuousOn_var (h : Balance p n K b a a') : ContinuousOn (var p a) (Ioi b) :=
  fun T hT ↦ by
    obtain ⟨v', h1, -⟩ := hasDerivAt_var (μ := p) h.abs_right h.shift h.cont hT le_rfl
    exact h1.continuousAt.continuousWithinAt

theorem continuousOn_var_left (h : Balance p n K b a a') : ContinuousOn (var n a) (Ioi b) :=
  fun T hT ↦ by
    obtain ⟨v', h1, -⟩ := hasDerivAt_var (μ := n) h.abs_left h.shift h.cont hT le_rfl
    exact h1.continuousAt.continuousWithinAt

theorem spread_nonneg (h : Balance p n K b a a') (T : ℝ) : 0 ≤ spread p n a T :=
  add_nonneg (var_nonneg h.abs_right a T) (var_nonneg h.abs_left a T)

/-- The costs of the two halves are at most the total cost. -/
theorem costs_le (h : Balance p n K b a a') {S L : ℝ} (hS : b < S) (hL : 0 ≤ L) :
    ∫ s in (0 : ℝ)..L, s * var p a (S + s) ≤ ∫ s in (0 : ℝ)..L, s * spread p n a (S + s) ∧
    ∫ s in (0 : ℝ)..L, s * var n a (S + s) ≤ ∫ s in (0 : ℝ)..L, s * spread p n a (S + s) := by
  have hi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi b)) :
      IntervalIntegrable (fun s ↦ s * f (S + s)) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hL]
    refine continuousOn_id.mul (hf.comp (by fun_prop) fun s hs ↦ ?_)
    simp only [mem_Ioi]; linarith [hs.1]
  have hsum := h.continuousOn_var.add h.continuousOn_var_left
  constructor
  · refine intervalIntegral.integral_mono_on hL (hi h.continuousOn_var) (hi hsum) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (var_nonneg h.abs_left a _)) hs.1
  · refine intervalIntegral.integral_mono_on hL (hi h.continuousOn_var_left) (hi hsum) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (var_nonneg h.abs_right a _)) hs.1

/-- Both halves from the time `S`, at the scale `2 ρ`. -/
theorem halves (h : Balance p n K b a a') {S ρ J A L : ℝ} (hJ : 0 < J) (hA : 0 ≤ A)
    (hS : b < S) (hlate : ∀ T, S ≤ T → |a' T| ≤ K / 8 ∧ |mean p a T - K| ≤ K / 8 ∧
      |mean n a T + K| ≤ K / 8) (hρ : 0 < ρ) (hL : L = (4 * A + 6 * J * K) / K) (hLρ : 2 ≤ L * ρ) :
    let k := (mean p a (S + L * ρ) - mean n a (S + L * ρ)) / 2
    let N := cost K (K / 8) * (ρ * (1 / ρ + startCost (spread p n a) L ρ S))
    Half k (K / 8) (K / 2) A (J / 2) (2 * K + 6 * K ^ 2 * (J / 2)) (2 * ρ) N
      (cfactor (lawAt p a S) 1 k (mean p a (S + L * ρ))) ∧
    Half k (K / 8) (K / 2) A (J / 2) (2 * K + 6 * K ^ 2 * (J / 2)) (2 * ρ) N
      (cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) S) 1 k
        (mean (n.map Neg.neg) (fun T ↦ -a T) (S + L * ρ))) := by
  intro k N
  have hK := h.pos
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hc := h.costs_le hS (by linarith : 0 ≤ L * ρ)
  have hNe : N = cost K (K / 8) * (1 + ∫ s in (0 : ℝ)..(L * ρ), s * spread p n a (S + s)) := by
    rw [← startCost_eq hρ hL0]
    simp only [N]
    rw [mul_add ρ, mul_one_div_cancel hρ.ne']
  have hcost : 0 ≤ cost K (K / 8) := by linarith [one_le_cost hK.le (by positivity : 0 ≤ K / 8)]
  obtain ⟨-, h1, h2⟩ := hlate (S + L * ρ) (by linarith)
  rw [abs_le] at h1 h2
  have hk : k = (mean p a (S + L * ρ) - mean n a (S + L * ρ)) / 2 := rfl
  have hlarge {m : ℝ} (hm : 7 / 8 * K ≤ m) :
      A * (2 * ρ) + J / 2 * (2 * ρ) * (k + K) ≤ L * ρ * (m - K / 8) := by
    have e1 : k + K ≤ 3 * K := by linarith
    have e2 : L * ρ * (K / 2) = 2 * A * ρ + 3 * J * K * ρ := by rw [hL]; field_simp; ring
    have e3 : L * ρ * (K / 2) ≤ L * ρ * (m - K / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e4 : J * ρ * (k + K) ≤ J * ρ * (3 * K) := mul_le_mul_of_nonneg_left e1 (by positivity)
    linarith
  constructor
  · exact h.half hS hLρ (fun T hT ↦ (hlate T hT).1) (by linarith) (by linarith) (by positivity)
      (by linarith) (by linarith) (by positivity) hA (by positivity) (hlarge (by linarith))
      (by rw [hNe]; exact mul_le_mul_of_nonneg_left (by linarith [hc.1]) hcost)
  · have : NeZero (n.map Neg.neg) :=
      ⟨(Measure.map_ne_zero_iff measurable_neg.aemeasurable).mpr (NeZero.ne n)⟩
    have hr := h.reflect
    have hm := mean_reflect n a (S + L * ρ)
    refine hr.half hS hLρ (fun T hT ↦ by rw [abs_neg]; exact (hlate T hT).1) (by rw [hm]; linarith)
      (by rw [hm]; linarith) (by positivity)
      (by linarith) (by linarith) (by positivity) hA (by positivity)
      (hlarge (by rw [hm]; linarith)) ?_
    rw [hNe]
    simp only [var_reflect]
    exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hcost

end Balance

end MMSE.Bounded.Tilt
