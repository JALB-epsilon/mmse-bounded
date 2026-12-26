import Bounded.TwoSided
import Bounded.Drift
import Bounded.InitialBound

/-! Size of the two factors on a time interval centered at `S`, with the means at the time `S`. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

theorem integral_lawAt (p : Measure ℝ) (a : ℝ → ℝ) (S : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(lawAt p a S) = (∫ x, g x * exp (psi a S x) ∂p) / mom p a 0 S := by
  rw [lawAt, integral_tilted, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  rw [← mom_zero]
  ring

theorem neZero_neg (n : Measure ℝ) [NeZero n] : NeZero (n.map Neg.neg) :=
  ⟨(Measure.map_ne_zero_iff measurable_neg.aemeasurable).mpr (NeZero.ne n)⟩

/-- The constant in the two-sided bounds. -/
def twoCost (K A : ℝ) : ℝ := 2 + 6 * K * (K + A) + 2 * exp (2 * K * (K + A) + K ^ 2)

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

theorem continuousOn_spread (h : Balance p n K b a a') : ContinuousOn (spread p n a) (Ioi b) :=
  h.continuousOn_var.add h.continuousOn_var_left

/-- Integrals over parts of an interval. -/
theorem integral_part (h : Balance p n K b a a') {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi b))
    (hfs : ∀ t, f t ≤ spread p n a t) {r s c d : ℝ} (hr : b < r)
    (hrc : r ≤ c) (hcd : c ≤ d) (hds : d ≤ s) :
    ∫ t in c..d, f t ≤ ∫ t in r..s, spread p n a t := by
  have hi {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi b)) {x y : ℝ} (hx : b < x) (hxy : x ≤ y) :
      IntervalIntegrable g volume x y := (hg.mono fun t ht ↦ by
    rw [uIcc_of_le hxy] at ht; exact hx.trans_le ht.1).intervalIntegrable
  have hsc := h.continuousOn_spread
  calc _ ≤ ∫ t in c..d, spread p n a t :=
        intervalIntegral.integral_mono_on hcd (hi hf (hr.trans_le hrc) hcd)
          (hi hsc (hr.trans_le hrc) hcd) fun t _ ↦ hfs t
    _ ≤ _ := intervalIntegral.integral_mono_interval hrc hcd hds
        (Eventually.of_forall fun t ↦ h.spread_nonneg t) (hi hsc hr (by linarith))

section Window

variable {S q A : ℝ}

/-- Change of a mean. -/
theorem mean_change (h : Balance p n K b a a') (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A) {t : ℝ} (ht : |t| ≤ q) :
    |mean p a (S + t) - mean p a S| ≤
      (K + A) * ∫ s in (S - q - 1)..(S + q), spread p n a s := by
  have hq : 0 ≤ q := (abs_nonneg t).trans ht
  have ht' := abs_le.mp ht
  have hK := h.pos
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA S ⟨by linarith, by linarith⟩)
  have key {x y : ℝ} (hx : S - q - 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ S + q) :
      |mean p a y - mean p a x| ≤ (K + A) * ∫ s in (S - q - 1)..(S + q), spread p n a s := by
    refine (abs_sub_le_integral (hS.trans_le hx) hxy h.continuousOn_var fun z hz ↦
      hasDerivAt_mean_abs h.abs_right h.shift h.cont (hS.trans_le (hx.trans hz.1))
        (hA z ⟨hx.trans hz.1, hz.2.trans hy⟩)).trans ?_
    refine mul_le_mul_of_nonneg_left (h.integral_part h.continuousOn_var
      (fun t ↦ ?_) hS hx hxy hy) (by positivity)
    exact le_add_of_nonneg_right (var_nonneg h.abs_left a t)
  rcases le_total 0 t with h0 | h0
  · exact key (by linarith) (by linarith) (by linarith)
  · rw [abs_sub_comm]
    exact key (by linarith) (by linarith) (by linarith)

theorem mean_change_left (h : Balance p n K b a a') (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A) {t : ℝ} (ht : |t| ≤ q) :
    |mean n a (S + t) - mean n a S| ≤
      (K + A) * ∫ s in (S - q - 1)..(S + q), spread p n a s := by
  have := neZero_neg n
  have := neZero_neg p
  have h1 := h.reflect.mean_change hS (fun T hT ↦ by rw [abs_neg]; exact hA T hT) ht
  rw [mean_reflect, mean_reflect, ← neg_sub', abs_neg] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [spread, var_reflect]
  exact add_comm _ _

/-- The balance point moves with nearly constant velocity. -/
theorem shift_change (h : Balance p n K b a a') (hq : 1 ≤ q) (hS : b < S - q - 1)
    (hA : ∀ T ∈ Icc (S - q - 1) (S + q), |a' T| ≤ A ∧ K ≤ mean p a T - mean n a T)
    {t : ℝ} (ht : |t| ≤ q) :
    |a (S + t) - a S + (mean p a S + mean n a S) / 2 * t| ≤
      (1 / (2 * K) + (K + A)) * (q * ∫ s in (S - q - 1)..(S + q), spread p n a s) := by
  have ht' := abs_le.mp ht
  have hK := h.pos
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA S ⟨by linarith, by linarith⟩).1
  set I := ∫ s in (S - q - 1)..(S + q), spread p n a s with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ h.spread_nonneg t
  set d := (mean p a S + mean n a S) / 2 with hd
  let v : ℝ → ℝ := fun x ↦ 1 / (2 * K) * spread p n a x + (K + A) * I
  have hv : ContinuousOn v (Ioi b) := (h.continuousOn_spread.const_mul _).add continuousOn_const
  have key {x y : ℝ} (hx : S - q ≤ x) (hxy : x ≤ y) (hy : y ≤ S + q) (hyx : y - x ≤ q) :
      |(a y + d * y) - (a x + d * x)| ≤ (1 / (2 * K) + (K + A)) * (q * I) := by
    refine (abs_sub_le_integral (f := fun x ↦ a x + d * x) (v := v) (c := 1) (b := b)
      (by linarith) hxy hv fun z hz ↦ ?_).trans ?_
    · have hzb : b < z := by linarith [hz.1]
      have hz' : z ∈ Icc (S - q - 1) (S + q) := ⟨by linarith [hz.1], hz.2.trans hy⟩
      refine ⟨a' z + d, ((h.shift z hzb).add ((hasDerivAt_id z).const_mul d)).congr_deriv
        (by ring), ?_⟩
      have hzS : |z - S| ≤ q := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have e1 := h.abs_velocity hzb (hA z hz').2
      have e2 := h.mean_change hS (fun T hT ↦ (hA T hT).1) hzS
      have e3 := h.mean_change_left hS (fun T hT ↦ (hA T hT).1) hzS
      rw [add_sub_cancel] at e2 e3
      rw [one_mul]
      change _ ≤ 1 / (2 * K) * (var p a z + var n a z) + (K + A) * I
      rw [abs_le] at e1 e2 e3 ⊢
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
    · have hi : IntervalIntegrable (spread p n a) volume x y :=
        (h.continuousOn_spread.mono fun t ht ↦ by
          rw [uIcc_of_le hxy] at ht
          have := ht.1
          exact show b < t by linarith).intervalIntegrable
      have e1 : ∫ z in x..y, v z = 1 / (2 * K) * (∫ z in x..y, spread p n a z) +
          (y - x) * ((K + A) * I) := by
        rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have e2 : ∫ z in x..y, spread p n a z ≤ I := h.integral_part h.continuousOn_spread
        (fun _ ↦ le_rfl) hS (by linarith) hxy hy
      have e3 : I ≤ q * I := le_mul_of_one_le_left hI0 hq
      rw [one_mul, e1, add_mul (1 / (2 * K)) (K + A)]
      refine add_le_add (mul_le_mul_of_nonneg_left (e2.trans e3) (by positivity)) ?_
      calc _ ≤ q * ((K + A) * I) := mul_le_mul_of_nonneg_right hyx (by positivity)
        _ = _ := by ring
  rcases le_total 0 t with h0 | h0
  · have := key (x := S) (y := S + t) (by linarith) (by linarith) (by linarith) (by linarith)
    calc _ = |a (S + t) + d * (S + t) - (a S + d * S)| := by congr 1; ring
      _ ≤ _ := this
  · have := key (x := S + t) (y := S) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [abs_sub_comm] at this
    calc _ = |a (S + t) + d * (S + t) - (a S + d * S)| := by congr 1; ring
      _ ≤ _ := this

end Window

end Balance

end MMSE.Bounded.Tilt
