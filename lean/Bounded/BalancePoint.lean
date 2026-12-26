import Bounded.HalfLaw
import Bounded.Split
import Bounded.Passages

/-! The balance point of the two halves of a law, and the same law seen from a starting time. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded.Tilt

/-- The two halves `p`, `n` of a law with end points `K`, `-K`, with equal weights at the
exponents `T x ^ 2 / 2 + a T x`, in the regime of large times. -/
structure Balance (p n : Measure ℝ) (K b : ℝ) (a a' : ℝ → ℝ) : Prop where
  pos : 0 < K
  right : ∀ᵐ x ∂p, 0 ≤ x ∧ x ≤ K
  left : ∀ᵐ x ∂n, -K ≤ x ∧ x ≤ 0
  shift : ∀ T, b < T → HasDerivAt a (a' T) T
  cont : ContinuousOn a' (Ioi b)
  equal : ∀ T, b < T → mom n a 0 T = mom p a 0 T
  slow : Tendsto a' atTop (𝓝 0)
  mean_right : Tendsto (mean p a) atTop (𝓝 K)
  mean_left : Tendsto (mean n a) atTop (𝓝 (-K))

variable {p : Measure ℝ} [IsFiniteMeasure p] [NeZero p] {K : ℝ}

/-- The law of a half at the time `S`. -/
def lawAt (p : Measure ℝ) (a : ℝ → ℝ) (S : ℝ) : Measure ℝ := p.tilted (psi a S)

/-- The shift from the time `S`. -/
def shiftAt (a : ℝ → ℝ) (S t : ℝ) : ℝ := a (S + t) - a S

theorem lawAt_prob (hK : ∀ᵐ x ∂p, |x| ≤ K) (a : ℝ → ℝ) (S : ℝ) :
    IsProbabilityMeasure (lawAt p a S) := by
  refine isProbabilityMeasure_tilted ?_
  simpa using integrable_weight hK a 0 S

omit [IsFiniteMeasure p] [NeZero p] in
theorem lawAt_ae {q : ℝ → Prop} (h : ∀ᵐ x ∂p, q x) (a : ℝ → ℝ) (S : ℝ) :
    ∀ᵐ x ∂(lawAt p a S), q x := (tilted_absolutelyContinuous p (psi a S)).ae_le h

theorem mom_lawAt (p : Measure ℝ) (a : ℝ → ℝ) (S : ℝ) (j : ℕ) (t : ℝ) :
    mom (lawAt p a S) (shiftAt a S) j t = mom p a j (S + t) / mom p a 0 S := by
  rw [mom, lawAt, integral_tilted, mom, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  rw [← mom_zero, show psi a (S + t) x = psi a S x + psi (shiftAt a S) t x by
    unfold psi shiftAt; ring, exp_add]
  ring

theorem mean_lawAt (hK : ∀ᵐ x ∂p, |x| ≤ K) (a : ℝ → ℝ) (S t : ℝ) :
    mean (lawAt p a S) (shiftAt a S) t = mean p a (S + t) := by
  have h := (mom_zero_pos hK a S).ne'
  rw [mean, mean, mom_lawAt, mom_lawAt, div_div_div_cancel_right₀ h]

theorem var_lawAt (hK : ∀ᵐ x ∂p, |x| ≤ K) (a : ℝ → ℝ) (S t : ℝ) :
    var (lawAt p a S) (shiftAt a S) t = var p a (S + t) := by
  have h := (mom_zero_pos hK a S).ne'
  rw [var, var, mean_lawAt hK, mom_lawAt, mom_lawAt, div_div_div_cancel_right₀ h]

/-- The weighted cost in the form used for the passages. -/
theorem startCost_eq {v : ℝ → ℝ} {L ρ S : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) :
    ρ * startCost v L ρ S = ∫ s in (0 : ℝ)..(L * ρ), s * v (S + s) := by
  have h0 : 0 ≤ L * ρ := by positivity
  have h1 : startCost v L ρ S = ∫ t in S..(S + L * ρ), (t - S) / ρ * v t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : S ≤ t ∧ t ≤ S + L * ρ
    · rw [if_pos ht, indicator_of_mem (show t ∈ Icc S (S + L * ρ) from ht)]
    · rw [if_neg ht, indicator_of_notMem (show t ∉ Icc S (S + L * ρ) from ht), zero_mul]
  rw [h1, ← intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := L * ρ)
    (fun t ↦ ρ * ((t - S) / ρ * v t)) S
  rw [add_zero] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only
  rw [add_sub_cancel_left]
  field_simp

variable {n : Measure ℝ} [IsFiniteMeasure n] [NeZero n] {b : ℝ} {a a' : ℝ → ℝ}

namespace Balance

omit [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n] in
theorem abs_right (h : Balance p n K b a a') : ∀ᵐ x ∂p, |x| ≤ K :=
  h.right.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, h.pos], hx.2⟩

omit [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n] in
theorem abs_left (h : Balance p n K b a a') : ∀ᵐ x ∂n, |x| ≤ K :=
  h.left.mono fun x hx ↦ abs_le.mpr ⟨hx.1, by linarith [hx.2, h.pos]⟩

omit [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n] in
/-- The law reflected about zero. -/
theorem reflect (h : Balance p n K b a a') :
    Balance (n.map Neg.neg) (p.map Neg.neg) K b (fun T ↦ -a T) (fun T ↦ -a' T) where
  pos := h.pos
  right := ae_reflect (measurableSet_Icc (a := (0 : ℝ)) (b := K))
    (h.left.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  left := ae_reflect (measurableSet_Icc (a := -K) (b := (0 : ℝ)))
    (h.right.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  shift T hT := (h.shift T hT).neg
  cont := h.cont.neg
  equal T hT := by rw [mom_reflect, mom_reflect, h.equal T hT]
  slow := by simpa using h.slow.neg
  mean_right := by
    have := h.mean_left.neg
    rw [neg_neg] at this
    exact this.congr fun T ↦ (mean_reflect n a T).symm
  mean_left := h.mean_right.neg.congr fun T ↦ (mean_reflect p a T).symm

omit [IsFiniteMeasure n] [NeZero n] in
/-- Bounds for the right half from the time `S`. -/
theorem half (h : Balance p n K b a a') {S B L k c κ A J R N : ℝ} (hS : b < S) (hh : 2 ≤ L)
    (hB : ∀ T, S ≤ T → |a' T| ≤ B) (hk : c + mean p a (S + L) / 2 ≤ k)
    (hκ : κ ≤ 2 * k - mean p a (S + L)) (hc : 0 ≤ c) (hk0 : 0 ≤ k) (hkK : k ≤ 2 * K) (hJ : 0 ≤ J)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hlarge : A * R + J * R * (k + K) ≤ L * (mean p a (S + L) - B))
    (hN : cost K B * (1 + ∫ s in (0 : ℝ)..L, s * var p a (S + s)) ≤ N) :
    Half k c κ A J (2 * K + 6 * K ^ 2 * J) R N
      (cfactor (lawAt p a S) 1 k (mean p a (S + L))) := by
  have := lawAt_prob h.abs_right a S
  have hm := mean_lawAt h.abs_right a S L
  rw [← hm] at hk hκ hlarge ⊢
  refine half_law (α' := fun t ↦ a' (S + t)) (b := b - S) (lawAt_ae h.right a S) (by linarith)
    (fun t ht ↦ ?_) ?_ (by simp [shiftAt]) hh (fun t ht ↦ hB _ (by linarith [ht.1])) hk hκ hc hk0 hkK
    hJ hA hR hlarge ?_
  · have h1 := (h.shift (S + t) (by linarith)).comp_const_add S t
    exact h1.sub_const _
  · exact h.cont.comp (by fun_prop) fun t ht ↦ by
      simp only [mem_Ioi] at ht ⊢; linarith
  · simpa only [var_lawAt h.abs_right] using hN

end Balance

end MMSE.Bounded.Tilt
