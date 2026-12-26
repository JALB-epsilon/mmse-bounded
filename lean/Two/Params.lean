import Bounded.Rates
import Bounded.Drift
import Bounded.Compare

/-! The motion of the parameters of one law: half gap, size of the weights and shift, with errors
of the size of the variances. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- **The rates of the parameters.** -/
theorem rates (h : Balance p n K b a a') : ∃ C T₁, 0 ≤ C ∧ b < T₁ ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
    K / 2 ≤ halfGap p n a T ∧ halfGap p n a T ≤ 2 * K ∧
    (∃ k', HasDerivAt (halfGap p n a) k' T ∧ |k'| ≤ C * spread p n a T) ∧
    (∃ l', HasDerivAt (fun T ↦ log (bigB p n a T)) l' T ∧
      |l' - (halfGap p n a T ^ 2 - Balance.slope p n a T ^ 2) / 2| ≤ C * spread p n a T) ∧
    ∃ s', HasDerivAt (fun T ↦ a T / T) s' T ∧
      |s' + Balance.slope p n a T / T| ≤ C * spread p n a T / T := by
  have hK := h.pos
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (h.tendsto_shift_div.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp)))
  set c := 1 / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  have gap_ge (T : ℝ) (hT : T₁ ≤ T) : K / 2 ≤ halfGap p n a T ∧ halfGap p n a T ≤ 2 * K := by
    obtain ⟨-, h2, h3⟩ := hl T hT
    have h2 := abs_le.mp h2
    have h3 := abs_le.mp h3
    constructor <;> rw [halfGap] <;> linarith
  refine ⟨9 * K / 8 + (1 / 2 + c * (2 * K) + 9 / 4 + c), max (max (T₁ + 1) T₂) 1, by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left (by linarith)), le_max_right _ _, fun T hT ↦ ?_⟩
  have hT1 : T₁ + 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT0 : 0 < T := by linarith [(le_max_right (max (T₁ + 1) T₂) 1).trans hT]
  have hTb : b < T := by linarith
  obtain ⟨l1, l2, l3⟩ := hl T (by linarith)
  have l2' := abs_le.mp l2
  have l3' := abs_le.mp l3
  obtain ⟨g1, g2⟩ := gap_ge T (by linarith)
  have hs1 : |a T / T| ≤ 1 := (hT₂ T hT2).le
  have hvp := var_nonneg h.abs_right a T
  have hvn := var_nonneg h.abs_left a T
  have hv : spread p n a T = var p a T + var n a T := rfl
  have hw := h.abs_velocity hTb (by linarith)
  rw [← hc, ← hv] at hw
  set v := spread p n a T with hvdef
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  obtain ⟨mp', dp, bp⟩ := hasDerivAt_mean_abs h.abs_right h.shift h.cont hTb l1
  obtain ⟨mn', dn, bn⟩ := hasDerivAt_mean_abs h.abs_left h.shift h.cont hTb l1
  set k := halfGap p n a T with hk
  set k' := (mp' - mn') / 2 with hk'
  have dk : HasDerivAt (halfGap p n a) k' T := (dp.sub dn).div_const 2
  have bk : |k'| ≤ 9 * K / 8 * v := by
    have bp' := abs_le.mp bp
    have bn' := abs_le.mp bn
    rw [hk', abs_le, hv]
    constructor <;> nlinarith
  have hk0 : 0 < k := by linarith
  set w := a' T + (mean p a T + mean n a T) / 2 with hwdef
  have hm0 := mom_zero_pos h.abs_right a T
  have da := h.shift T hTb
  refine ⟨g1, g2, ⟨k', dk, bk.trans ?_⟩, ?_, ?_⟩
  · have : 0 ≤ (1 / 2 + c * (2 * K) + 9 / 4 + c) * v := by positivity
    linarith
  · have d1 := (hasDerivAt_mom h.abs_right h.shift h.cont 0 hTb).log hm0.ne'
    have d2 := dk.log hk0.ne'
    have d3 := (da.pow 2).div ((hasDerivAt_id T).const_mul 2) (by simpa using hT0.ne')
    have d4 := ((d1.const_add (log 2)).add d2).add d3
    refine ⟨_, d4.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [lt_mem_nhds (show T₁ < T by linarith)] with t ht
      have ht0 : 0 < halfGap p n a t := by linarith [(gap_ge t ht.le).1]
      have htm := mom_zero_pos h.abs_right a t
      simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, id_eq]
      rw [bigB, log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) ht0.ne',
        log_mul two_ne_zero htm.ne', log_exp]
    have e2 : mom p a 2 T / mom p a 0 T = var p a T + mean p a T ^ 2 := by rw [var]; ring
    have e1 : (mom p a (0 + 2) T / 2 + a' T * mom p a (0 + 1) T) / mom p a 0 T =
        (var p a T + mean p a T ^ 2) / 2 + a' T * mean p a T := by
      rw [← e2, mean]; ring
    rw [e1]
    have e3 : (var p a T + mean p a T ^ 2) / 2 + a' T * mean p a T + k' / k +
        ((2 : ℕ) * a T ^ (2 - 1) * a' T * (2 * id T) - a T ^ 2 * (2 * 1)) / (2 * id T) ^ 2 -
        (k ^ 2 - Balance.slope p n a T ^ 2) / 2 =
        var p a T / 2 + w * mean p a T + k' / k + a T / T * w := by
      rw [hk, hwdef, Balance.slope, middle, halfGap]
      simp only [id_eq]
      field_simp
      ring
    refine le_of_eq_of_le (congrArg _ e3) ?_
    have b1 : |var p a T / 2| ≤ 1 / 2 * v := by
      rw [abs_of_nonneg (by positivity), hv]; linarith
    have b2 : |w * mean p a T| ≤ c * v * (2 * K) := by
      rw [abs_mul]
      exact mul_le_mul hw (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    have b3 : |k' / k| ≤ 9 / 4 * v := by
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      refine bk.trans ?_
      have := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 9 / 4 * v)
      linarith
    have b4 : |a T / T * w| ≤ 1 * (c * v) := by
      rw [abs_mul]; exact mul_le_mul hs1 hw (abs_nonneg _) zero_le_one
    have b5 := abs_add_le (var p a T / 2 + w * mean p a T + k' / k) (a T / T * w)
    have b6 := abs_add_le (var p a T / 2 + w * mean p a T) (k' / k)
    have b7 := abs_add_le (var p a T / 2) (w * mean p a T)
    have b8 : 0 ≤ 9 * K / 8 * v := by positivity
    linarith
  · refine ⟨_, da.div (hasDerivAt_id T) hT0.ne', ?_⟩
    have e1 : (a' T * id T - a T * 1) / id T ^ 2 + Balance.slope p n a T / T = w / T := by
      rw [hwdef, Balance.slope, middle]
      simp only [id_eq]
      field_simp
      ring
    refine le_of_eq_of_le (congrArg _ e1) ?_
    rw [abs_div, abs_of_pos hT0]
    refine div_le_div_of_nonneg_right (hw.trans ?_) hT0.le
    have : 0 ≤ (9 * K / 8 + (1 / 2 + c * (2 * K) + 9 / 4)) * v := by positivity
    linarith

/-- The variances do not grow much in one unit of time. -/
theorem spread_next (h : Balance p n K b a a') : ∃ C T₁, 0 ≤ C ∧ b < T₁ ∧ ∀ T, T₁ ≤ T →
    ∀ s ∈ Icc T (T + 1), spread p n a s ≤ C * spread p n a T := by
  have hK := h.pos
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  refine ⟨exp ((2 * K * (K + K / 8) + K ^ 2) * 1), T₁ + 1, (exp_pos _).le, by linarith,
    fun T hT s hs ↦ ?_⟩
  exact h.spread_window (q := 1) zero_le_one (by linarith)
    (fun t ht ↦ (hl t (by linarith [ht.1])).1) ⟨by linarith [hs.1], hs.2⟩

end MMSE.Two
