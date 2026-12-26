import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-! In every interval there is a point that is not too close to finitely many given points,
in the sense of the product of the distances. -/

noncomputable section
open Set Real MeasureTheory

namespace MMSE.Bounded

theorem mul_log_diff {a ρ : ℝ} (hρ : 0 < ρ) :
    ρ * log (ρ / 2) ≤ (a + ρ) * log (a + ρ) - a * log a := by
  have h1 {a : ℝ} (ha : 0 ≤ a) : ρ * log (ρ / 2) ≤ (a + ρ) * log (a + ρ) - a * log a := by
    have h2 : log (ρ / 2) ≤ log (a + ρ) := log_le_log (by positivity) (by linarith)
    have h3 : a * log a ≤ a * log (a + ρ) := by
      rcases ha.eq_or_lt with rfl | h
      · simp
      · exact mul_le_mul_of_nonneg_left (log_le_log h (by linarith)) ha
    nlinarith
  rcases le_or_gt 0 a with h | h
  · exact h1 h
  rcases le_or_gt (a + ρ) 0 with h' | h'
  · have h2 := h1 (a := -(a + ρ)) (by linarith)
    rw [show -(a + ρ) + ρ = -a by ring, log_neg_eq_log, log_neg_eq_log] at h2
    linarith
  · have h2 := Real.convexOn_mul_log.2 (mem_Ici.mpr h'.le)
      (mem_Ici.mpr (by linarith : 0 ≤ -a)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    rw [show 1 / 2 * (a + ρ) + 1 / 2 * -a = ρ / 2 by ring, log_neg_eq_log] at h2
    linarith

theorem integral_log_ge (p y₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * (log (ρ / 2) - 1) ≤ ∫ y in y₀..(y₀ + ρ), log (y - p) := by
  rw [intervalIntegral.integral_comp_sub_right (fun y ↦ log y), integral_log]
  have := mul_log_diff (a := y₀ - p) hρ
  rw [show y₀ + ρ - p = y₀ - p + ρ by ring]
  linarith

/-- A point far from all the given ones on average. -/
theorem exists_far {ι : Type*} [Fintype ι] (p : ι → ℝ) (y₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y ∈ Icc y₀ (y₀ + ρ), (ρ / 6) ^ Fintype.card ι ≤ ∏ i, |y - p i| := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨y₀, ⟨le_rfl, by linarith⟩, by simp⟩
  by_contra hcon
  push_neg at hcon
  have hle : y₀ ≤ y₀ + ρ := by linarith
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hint (i : ι) : IntervalIntegrable (fun y ↦ log (y - p i)) volume y₀ (y₀ + ρ) :=
    (intervalIntegral.intervalIntegrable_log' (a := y₀ - p i) (b := y₀ + ρ - p i)).comp_sub_right
      (p i) |>.congr_ae (by simp) |> fun h ↦ by simpa using h
  have h1 : n * (ρ * (log (ρ / 2) - 1)) ≤ ∫ y in y₀..(y₀ + ρ), ∑ i, log (y - p i) := by
    rw [intervalIntegral.integral_finset_sum fun i _ ↦ hint i]
    calc _ = ∑ _i : ι, ρ * (log (ρ / 2) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ integral_log_ge (p i) y₀ hρ
  have h2 : ∫ y in y₀..(y₀ + ρ), ∑ i, log (y - p i) ≤ ∫ _y in y₀..(y₀ + ρ), n * log (ρ / 6) := by
    refine intervalIntegral.integral_mono_ae_restrict hle
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i)
      intervalIntegrable_const ?_
    have h3 : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ range p :=
      (finite_range p).countable.ae_notMem _
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h3] with y hy hyp
    have h4 : ∀ i ∈ Finset.univ, |y - p i| ≠ 0 := fun i _ ↦
      abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hyp ⟨i, h.symm⟩)
    calc _ = log (∏ i, |y - p i|) := by
          rw [log_prod h4]; simp only [log_abs]
      _ ≤ log ((ρ / 6) ^ n) := log_le_log (Finset.prod_pos fun i hi ↦
          (abs_nonneg _).lt_of_ne' (h4 i hi)) (hcon y hy).le
      _ = _ := log_pow _ _
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h2
  have h5 : log (ρ / 6) = log (ρ / 2) - log 3 := by
    rw [← log_div (by positivity) (by norm_num)]; congr 1; ring
  have h6 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    linarith [exp_one_lt_d9]
  rw [h5] at h2
  nlinarith [mul_pos hn0 hρ]

end MMSE.Bounded
