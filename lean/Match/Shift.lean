import Match.Count
import Contour.Translate
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Shifts, reflections and differences of independent copies. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K L s t : ℝ}

omit [IsProbabilityMeasure μ] in
lemma centered_centered (s t : ℝ) : centered (centered μ s) t = centered μ (s+t) := by
  unfold centered
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp]
  ring

omit [IsProbabilityMeasure μ] in
@[simp] lemma centered_zero : centered μ 0 = μ := by simp [centered]

omit [IsProbabilityMeasure μ] in
lemma mirror_centered (s : ℝ) : mirror (centered μ s) = centered (mirror μ) (-s) := by
  unfold centered mirror
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp]
  ring

/-- A bounded law has compact support. -/
lemma compact_of_bound {μ : Measure ℝ} (h : ∀ᵐ x ∂μ, |x| ≤ K) : IsCompact μ.support := by
  refine (isCompact_Icc (a := -K) (b := K)).of_isClosed_subset Measure.isClosed_support ?_
  exact Measure.support_subset_of_isClosed isClosed_Icc (h.mono fun x hx => abs_le.mp hx)

omit [IsProbabilityMeasure μ] in
lemma ends_compact (h : Ends μ K) : IsCompact μ.support := compact_of_bound h.bound

lemma exists_of_pos {μ : Measure ℝ} {S : Set ℝ} (h : 0 < μ S) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∃ x ∈ S, p x := by
  obtain ⟨x,hx,hpx⟩ := ((frequently_ae_mem_iff.mpr h.ne').and_eventually hp).exists
  exact ⟨x,hx,hpx⟩

omit [IsProbabilityMeasure μ] in
/-- The two ends determine the position and the width. -/
theorem ends_shift (h : Ends μ K) (h' : Ends (centered μ s) L) : s = 0 ∧ K = L := by
  have hb : ∀ᵐ x ∂μ, |x-s| ≤ L := (ae_map_iff (f := fun x : ℝ => x-s) (by fun_prop)
    (measurableSet_le (by fun_prop) (by fun_prop))).mp h'.bound
  have h1 : K-s ≤ L := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨x,hx,hxs⟩ := exists_of_pos (h.end_right (c+s) (by linarith)) hb
    have := (abs_le.mp hxs).2
    have hx' : c+s < x := hx
    linarith
  have h2 : K+s ≤ L := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨x,hx,hxs⟩ := exists_of_pos (h.end_left (c-s) (by linarith)) hb
    have := (abs_le.mp hxs).1
    have hx' : x < -(c-s) := hx
    linarith
  have h3 : L ≤ K-s := by
    refine le_of_forall_lt fun c hc => ?_
    have h4 := h'.end_right c hc
    rw [centered, Measure.map_apply (by fun_prop) measurableSet_Ioi] at h4
    obtain ⟨x,hx,hxs⟩ := exists_of_pos h4 h.bound
    have hx' : c < x-s := hx
    linarith [(abs_le.mp hxs).2]
  have h4 : L ≤ K+s := by
    refine le_of_forall_lt fun c hc => ?_
    have h4 := h'.end_left c hc
    rw [centered, Measure.map_apply (by fun_prop) measurableSet_Iio] at h4
    obtain ⟨x,hx,hxs⟩ := exists_of_pos h4 h.bound
    have hx' : x-s < -c := hx
    linarith [(abs_le.mp hxs).1]
  constructor <;> linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem ends_centered (h : Ends μ K) (h' : Ends ν L) (he : centered μ s = centered ν t) :
    μ = ν ∧ K = L := by
  have h1 : centered μ (s-t) = ν := by
    have := congrArg (fun κ => centered κ (-t)) he
    simpa [centered_centered, sub_eq_add_neg] using this
  rw [← h1] at h'
  obtain ⟨h2,h3⟩ := ends_shift h h'
  rw [h2, centered_zero] at h1
  exact ⟨h1,h3⟩

omit [IsProbabilityMeasure μ] in
theorem ends_mirror (h : Ends μ K) : Ends (mirror μ) K := by
  refine ⟨h.pos,?_,fun c hc => ?_,fun c hc => ?_⟩
  · refine (ae_map_iff (f := fun x : ℝ => -x) (by fun_prop)
      (measurableSet_le (by fun_prop) (by fun_prop))).mpr (h.bound.mono fun x hx => ?_)
    rwa [abs_neg]
  · rw [mirror, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    refine (h.end_left c hc).trans_le (measure_mono fun x hx => ?_)
    have hx' : x < -c := hx
    change c < -x
    linarith
  · rw [mirror, Measure.map_apply (by fun_prop) measurableSet_Iio]
    refine (h.end_right c hc).trans_le (measure_mono fun x hx => ?_)
    have hx' : c < x := hx
    change -x < -c
    linarith

/-- A law with the same zeros as its reflection is even when its ends are opposite. -/
theorem mirror_eq (h : Ends μ K) (hm : Matching μ (mirror μ)) : mirror μ = μ :=
  (ends_centered h (ends_mirror h) hm.centered_eq).1.symm

/-- The law of the difference of two independent copies. -/
def pair (μ : Measure ℝ) : Measure ℝ := (μ.prod μ).map fun p => p.1-p.2

instance : IsProbabilityMeasure (pair μ) := Measure.isProbabilityMeasure_map (by fun_prop)

theorem pair_M (z : ℂ) : M (pair μ) z = M μ z * M (mirror μ) z := by
  rw [mirror_M]
  unfold M moment pair
  rw [integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by unfold tilt; fun_prop))]
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (integral_prod_mul
    (fun x : ℝ => tilt 0 z x * (x:ℂ)^0) fun x : ℝ => tilt 0 (-z) x * (x:ℂ)^0)
  dsimp only
  unfold tilt
  rw [pow_zero, mul_one, pow_zero, mul_one, pow_zero, mul_one, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem pair_ends (h : Ends μ K) : Ends (pair μ) (2*K) := by
  have hm : Measurable fun p : ℝ × ℝ => p.1-p.2 := by fun_prop
  refine ⟨by linarith [h.pos],?_,fun c hc => ?_,fun c hc => ?_⟩
  · refine (ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.bound,
      Measure.quasiMeasurePreserving_snd.ae h.bound] with p h1 h2
    rw [abs_le] at *
    constructor <;> linarith
  · rw [pair, Measure.map_apply hm measurableSet_Ioi]
    have h1 := ENNReal.mul_pos (h.end_right (c/2) (by linarith)).ne'
      (h.end_left (c/2) (by linarith)).ne'
    rw [← Measure.prod_prod] at h1
    refine h1.trans_le (measure_mono ?_)
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hu' : c/2 < u := hu
    have hv' : v < -(c/2) := hv
    change c < u-v
    linarith
  · rw [pair, Measure.map_apply hm measurableSet_Iio]
    have h1 := ENNReal.mul_pos (h.end_left (c/2) (by linarith)).ne'
      (h.end_right (c/2) (by linarith)).ne'
    rw [← Measure.prod_prod] at h1
    refine h1.trans_le (measure_mono ?_)
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hu' : u < -(c/2) := hu
    have hv' : c/2 < v := hv
    change u-v < -c
    linarith

theorem order_ord (hμ : IsCompact μ.support) (w : ℂ) : analyticOrderAt (M μ) w = ord μ w :=
  (order_at hμ w).eq

theorem ord_zero : ord μ 0 = 0 := by
  unfold ord analyticOrderNatAt
  by_cases h : AnalyticAt ℂ (M μ) 0
  · rw [h.analyticOrderAt_eq_zero.mpr (by simp)]
    rfl
  · rw [analyticOrderAt_of_not_analyticAt h]
    rfl

theorem pair_order (hμ : IsCompact μ.support) (w : ℂ) :
    analyticOrderAt (M (pair μ)) w = (ord μ w + ord (mirror μ) w : ℕ) := by
  have h : M (pair μ) = M μ * M (mirror μ) := funext fun z => pair_M z
  rw [h, analyticOrderAt_mul (M_entire hμ w) (M_entire (mirror_compact hμ) w), order_ord hμ,
    order_ord (mirror_compact hμ), Nat.cast_add]

/-- Two laws with equal orders at every nonzero point. -/
theorem matching_of_ord (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : ∀ w, w ≠ 0 → ord μ w = ord ν w) : Matching μ ν := by
  refine ⟨hμ,hν,fun w => ?_⟩
  rw [order_ord hμ, order_ord hν]
  by_cases hw : w = 0
  · rw [hw, ord_zero, ord_zero]
  · rw [h w hw]

end MMSE.Symm
