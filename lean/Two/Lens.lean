import Two.Size
import Two.Parts
import Two.Segment
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The transform away from the segment. The energy on a curved path between the two zeros at one
time is bounded by the energy on the segment one unit of time later. Two curved paths enclose a
lens, and Cauchy's formula gives a bound inside. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two

/-- A curved path between the points `A - b i` and `A + b i`. -/
def arc (A b θ x : ℝ) : ℂ := A + b * x * Complex.I + θ * (1 - x ^ 2)

/-- Its slope. -/
def arcX (b θ x : ℝ) : ℂ := b * Complex.I - 2 * θ * x

theorem hasDerivAt_arc (A b θ x : ℝ) : HasDerivAt (arc A b θ) (arcX b θ x) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 := (((h1.const_mul (b : ℂ)).mul_const Complex.I).const_add (A : ℂ)).add
    (((h1.pow 2).const_sub 1).const_mul (θ : ℂ))
  refine h2.congr_deriv ?_
  rw [arcX]
  push_cast
  ring

theorem hasDerivAt_arcX (b θ x : ℝ) : HasDerivAt (arcX b θ) (-2 * θ : ℂ) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  refine ((h1.const_mul (2 * θ : ℂ)).const_sub (b * Complex.I)).congr_deriv ?_
  ring

theorem arc_right (A b θ : ℝ) : arc A b θ 1 = A + b * Complex.I := by simp [arc]

theorem arc_left (A b θ : ℝ) : arc A b θ (-1) = A - b * Complex.I := by simp [arc]; ring

theorem continuous_arc (A b θ : ℝ) : Continuous (arc A b θ) := by unfold arc; fun_prop

theorem continuous_arcX (b θ : ℝ) : Continuous (arcX b θ) := by unfold arcX; fun_prop

theorem arcX_re (b θ x : ℝ) : (arcX b θ x).re = -(2 * θ * x) := by simp [arcX]

theorem arcX_im (b θ x : ℝ) : (arcX b θ x).im = b := by simp [arcX]

/-- A path with a small curvature is almost vertical. -/
theorem arcX_facts {b θ x b₀ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hθ : 4 * |θ| ≤ b₀)
    (hx : x ∈ Icc (-1 : ℝ) 1) : arcX b θ x ≠ 0 ∧ b₀ ≤ ‖arcX b θ x‖ ∧
      (conj (arcX b θ x) / arcX b θ x).re ≤ -(1 / 2) := by
  have h1 : b ≤ ‖arcX b θ x‖ := by
    have := Complex.abs_im_le_norm (arcX b θ x)
    rw [arcX_im] at this
    exact (le_abs_self b).trans this
  have h0 : arcX b θ x ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨h0, hb.trans h1, ?_⟩
  have hs : (2 * θ * x) ^ 2 ≤ (b / 2) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_mul, abs_two]
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    have := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * |θ|) hx1
    linarith
  have hb0 : 0 < b := hb₀.trans_le hb
  have hn : 0 < Complex.normSq (arcX b θ x) := Complex.normSq_pos.mpr h0
  have e : (conj (arcX b θ x) / arcX b θ x).re =
      ((2 * θ * x) ^ 2 - b ^ 2) / Complex.normSq (arcX b θ x) := by
    rw [Complex.div_re, Complex.conj_re, Complex.conj_im, arcX_re, arcX_im]
    ring
  rw [e, div_le_iff₀ hn, Complex.normSq_apply, arcX_re, arcX_im]
  nlinarith [sq_nonneg b]

variable {μ : Measure ℝ} {f : ℝ → ℝ} {K : ℝ}

/-- The derivative of the transform along a path at a fixed time. -/
theorem Dens.hasDerivAt_path (h : Dens μ f K) (T : ℝ) {γ γ' : ℝ → ℂ} (hγ : ∀ x, HasDerivAt γ (γ' x) x)
    (hγ' : Continuous γ') (x : ℝ) :
    HasDerivAt (fun x ↦ tr μ f T (γ x)) (γ' x * tr μ (Two.pw 1 f) T (γ x)) x := by
  refine (h.hasDerivAt (τ := fun _ ↦ T) (τ' := fun _ ↦ 0) (s₀ := x - 1) (by linarith)
    (fun t _ ↦ hasDerivAt_const t T) (fun t _ ↦ hγ t) continuousOn_const hγ'.continuousOn).congr_deriv ?_
  simp

/-- **Integration by parts on a curved path.** -/
theorem arc_parts (h : Dens μ f K) (T : ℝ) {A b θ b₀ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (hθ : 4 * |θ| ≤ b₀) (h1 : tr μ f T (A + b * Complex.I) = 0) :
    (1 / 2) * (∫ x in (-1 : ℝ)..1, ‖tr μ (pw 1 f) T (arc A b θ x)‖ ^ 2) -
      1 / (2 * b₀) * (∫ x in (-1 : ℝ)..1, ‖tr μ f T (arc A b θ x)‖ * ‖tr μ (pw 1 f) T (arc A b θ x)‖) ≤
    ∫ x in (-1 : ℝ)..1, (conj (tr μ f T (arc A b θ x)) * tr μ (pw 2 f) T (arc A b θ x)).re := by
  set g₀ : ℝ → ℂ := fun x ↦ tr μ f T (arc A b θ x) with hg₀
  set g₁ : ℝ → ℂ := fun x ↦ tr μ (pw 1 f) T (arc A b θ x) with hg₁
  set g₂ : ℝ → ℂ := fun x ↦ tr μ (pw 2 f) T (arc A b θ x) with hg₂
  have hb0 : 0 < b := hb₀.trans_le hb
  have hc {j : ℕ} : Continuous fun x ↦ tr μ (pw j f) T (arc A b θ x) :=
    (h.pw j).continuous.comp (continuous_const.prodMk (continuous_arc A b θ))
  have c0 : Continuous g₀ := h.continuous.comp (continuous_const.prodMk (continuous_arc A b θ))
  have c1 : Continuous g₁ := hc
  have c2 : Continuous g₂ := hc
  have cX := continuous_arcX b θ
  have ne (x : ℝ) : arcX b θ x ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    rw [arcX_im, Complex.zero_im] at this
    linarith
  have d0 (x : ℝ) : HasDerivAt g₀ (arcX b θ x * g₁ x) x := h.hasDerivAt_path T (hasDerivAt_arc A b θ) cX x
  have d1 (x : ℝ) : HasDerivAt g₁ (arcX b θ x * g₂ x) x := by
    have := (h.pw 1).hasDerivAt_path T (hasDerivAt_arc A b θ) cX x
    rwa [pw_pw] at this
  -- the boundary term
  let B : ℝ → ℂ := fun x ↦ conj (g₀ x) * (g₁ x / arcX b θ x)
  let B' : ℝ → ℂ := fun x ↦ conj (arcX b θ x) / arcX b θ x * (conj (g₁ x) * g₁ x) +
    conj (g₀ x) * g₂ x + conj (g₀ x) * g₁ x * (2 * θ / arcX b θ x ^ 2)
  have cc {g : ℝ → ℂ} (hg : Continuous g) : Continuous fun x ↦ conj (g x) := Complex.continuous_conj.comp hg
  have cB : Continuous B' := by
    refine (((cc cX).div cX ne).mul ((cc c1).mul c1)).add ((cc c0).mul c2) |>.add
      (((cc c0).mul c1).mul (continuous_const.div (cX.pow 2) fun x ↦ pow_ne_zero 2 (ne x)))
  have dB (x : ℝ) : HasDerivAt B (B' x) x := by
    have e0 : HasDerivAt (fun x ↦ conj (g₀ x)) (conj (arcX b θ x * g₁ x)) x :=
      hasDerivAt_conj (d0 x)
    refine (e0.mul ((d1 x).div (hasDerivAt_arcX b θ x) (ne x))).congr_deriv ?_
    have := ne x
    simp only [B', map_mul, Pi.div_apply]
    field_simp
    ring
  have hB := int_deriv_zero dB cB
    (by simp only [B, g₀]; rw [arc_right, h1, map_zero, zero_mul])
    (by
      have h2 : tr μ f T (A - b * Complex.I) = 0 := by
        have e : (A : ℂ) - b * Complex.I = conj (A + b * Complex.I) := by
          rw [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring
        rw [e, tr_conj, h1, map_zero]
      simp only [B, g₀]; rw [arc_left, h2, map_zero, zero_mul])
  have hre : ∫ x in (-1 : ℝ)..1, (B' x).re = 0 := by
    rw [← cint_re cB, hB, Complex.zero_re]
  have cre : Continuous fun x ↦ (conj (g₀ x) * g₂ x).re := Complex.continuous_re.comp ((cc c0).mul c2)
  have key : 0 ≤ ∫ x in (-1 : ℝ)..1, ((conj (g₀ x) * g₂ x).re - 1 / 2 * ‖g₁ x‖ ^ 2 +
      1 / (2 * b₀) * (‖g₀ x‖ * ‖g₁ x‖) - (B' x).re) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    obtain ⟨-, n1, n2⟩ := arcX_facts hb₀ hb hθ hx
    have e1 : conj (g₁ x) * g₁ x = ((‖g₁ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : (conj (arcX b θ x) / arcX b θ x * (conj (g₁ x) * g₁ x)).re =
        (conj (arcX b θ x) / arcX b θ x).re * ‖g₁ x‖ ^ 2 := by rw [e1, Complex.re_mul_ofReal]
    have e3 : (conj (g₀ x) * g₁ x * (2 * θ / arcX b θ x ^ 2)).re ≤
        1 / (2 * b₀) * (‖g₀ x‖ * ‖g₁ x‖) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm (1 / (2 * b₀))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        div_le_div_iff₀ (pow_pos (hb₀.trans_le n1) 2) (by positivity)]
      have n3 := pow_le_pow_left₀ hb₀.le n1 2
      nlinarith [abs_nonneg θ]
    simp only [B', Complex.add_re, e2]
    have n4 := mul_le_mul_of_nonneg_right n2 (sq_nonneg ‖g₁ x‖)
    linarith
  have i1 : IntervalIntegrable (fun x ↦ (conj (g₀ x) * g₂ x).re) volume (-1) 1 :=
    cre.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x ↦ 1 / 2 * ‖g₁ x‖ ^ 2) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i3 : IntervalIntegrable (fun x ↦ 1 / (2 * b₀) * (‖g₀ x‖ * ‖g₁ x‖)) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i4 : IntervalIntegrable (fun x ↦ (B' x).re) volume (-1) 1 :=
    (Complex.continuous_re.comp cB).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((i1.sub i2).add i3) i4, hre, sub_zero,
    intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  linarith

/-- The constant in the growth of the energy along curved paths. -/
def bendN (b₀ G : ℝ) : ℝ := 1 / (2 * b₀) + 2 * (2 * G + b₀)

set_option maxHeartbeats 1000000 in
/-- **The energy on a curved path** is at most the energy on the segment one unit of time later. -/
theorem bent_energy (h : Dens μ f K) {A A' b b' : ℝ → ℝ} {T₀ T θ₀ b₀ G : ℝ} (hT : T₀ < T)
    (dA : ∀ t, T₀ < t → HasDerivAt A (A' t) t) (db : ∀ t, T₀ < t → HasDerivAt b (b' t) t)
    (cA : ContinuousOn A' (Ioi T₀)) (cb : ContinuousOn b' (Ioi T₀))
    (h1 : ∀ t, T₀ < t → tr μ f t (A t + b t * Complex.I) = 0) (hb₀ : 0 < b₀)
    (hb : ∀ t ∈ Icc T (T + 1), b₀ ≤ b t ∧ |A' t| ≤ G ∧ |b' t| ≤ G) (hθ : 4 * |θ₀| ≤ b₀) :
    ∫ x in (-1 : ℝ)..1, ‖tr μ f T (arc (A T) (b T) θ₀ x)‖ ^ 2 ≤ Real.exp (bendN b₀ G ^ 2 / 2) *
      ∫ x in (-1 : ℝ)..1, ‖tr μ f (T + 1) (arc (A (T + 1)) (b (T + 1)) 0 x)‖ ^ 2 := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hb T ⟨le_rfl, by linarith⟩).2.1
  set N := bendN b₀ G with hN
  have hN0 : 0 ≤ N := by rw [hN, bendN]; positivity
  let θ : ℝ → ℝ := fun t ↦ θ₀ * (T + 1 - t)
  let γ : ℝ → ℝ → ℂ := fun t x ↦ arc (A t) (b t) (θ t) x
  let γ' : ℝ → ℝ → ℂ := fun t x ↦ A' t + b' t * x * Complex.I - θ₀ * (1 - x ^ 2)
  have dθ (t : ℝ) : HasDerivAt θ (-θ₀) t := by
    refine (((hasDerivAt_id t).const_sub (T + 1)).const_mul θ₀).congr_deriv ?_
    ring
  have dγ (x : ℝ) (t : ℝ) (ht : T₀ < t) : HasDerivAt (fun t ↦ γ t x) (γ' t x) t := by
    refine (((dA t ht).ofReal_comp.add (((db t ht).ofReal_comp.mul_const (x : ℂ)).mul_const
      Complex.I)).add ((dθ t).ofReal_comp.mul_const (1 - (x : ℂ) ^ 2))).congr_deriv ?_
    simp only [γ']
    push_cast
    ring
  have on {u u' : ℝ → ℝ} (hu : ∀ t, T₀ < t → HasDerivAt u (u' t) t) : ContinuousOn u (Ioi T₀) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have k {u : ℝ → ℝ} (hu : ContinuousOn u (Ioi T₀)) :
      ContinuousOn (fun q : ℝ × ℝ ↦ ((u q.1 : ℝ) : ℂ)) (Ioi T₀ ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn (hu.comp continuousOn_fst fun q hq ↦ hq.1)
  have kx : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.2 : ℝ) : ℂ)) (Ioi T₀ ×ˢ univ) := by fun_prop
  have kI : ContinuousOn (fun _ : ℝ × ℝ ↦ Complex.I) (Ioi T₀ ×ˢ univ) := continuousOn_const
  have kγ : ContinuousOn (fun q : ℝ × ℝ ↦ γ q.1 q.2) (Ioi T₀ ×ˢ univ) :=
    ((k (on dA)).add (((k (on db)).mul kx).mul kI)).add
      ((k (fun t _ ↦ (dθ t).continuousAt.continuousWithinAt)).mul (continuousOn_const.sub (kx.pow 2)))
  have kγ' : ContinuousOn (fun q : ℝ × ℝ ↦ γ' q.1 q.2) (Ioi T₀ ×ˢ univ) :=
    ((k cA).add (((k cb).mul kx).mul kI)).sub
      (continuousOn_const.mul (continuousOn_const.sub (kx.pow 2)))
  have ktr {g : ℝ → ℝ} (hg : Dens μ g K) :
      ContinuousOn (fun q : ℝ × ℝ ↦ tr μ g q.1 (γ q.1 q.2)) (Ioi T₀ ×ˢ univ) :=
    hg.continuous.comp_continuousOn (continuousOn_fst.prodMk kγ)
  let u : ℝ → ℝ → ℂ := fun t x ↦ tr μ f t (γ t x)
  let u' : ℝ → ℝ → ℂ := fun t x ↦ tr μ (pw 2 f) t (γ t x) / 2 + γ' t x * tr μ (pw 1 f) t (γ t x)
  have du (x : ℝ) (t : ℝ) (ht : T₀ < t) : HasDerivAt (fun t ↦ u t x) (u' t x) t := by
    refine (h.hasDerivAt (τ := id) (τ' := fun _ ↦ 1) ht (fun t _ ↦ hasDerivAt_id t) (dγ x)
      continuousOn_const ?_).congr_deriv ?_
    · exact kγ'.comp (f := fun t : ℝ ↦ (t, x)) (by fun_prop) fun t ht ↦ ⟨ht, mem_univ _⟩
    · simp only [u', id]; push_cast; ring
  have ku : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Ioi T₀ ×ˢ univ) := ktr h
  have ku' : ContinuousOn (fun q : ℝ × ℝ ↦ u' q.1 q.2) (Ioi T₀ ×ˢ univ) :=
    ((ktr (h.pw 2)).div_const 2).add (kγ'.mul (ktr (h.pw 1)))
  have cu (t : ℝ) : Continuous (u t) :=
    h.continuous.comp (continuous_const.prodMk (continuous_arc _ _ _))
  have cv (j : ℕ) (t : ℝ) : Continuous fun x ↦ tr μ (pw j f) t (γ t x) :=
    (h.pw j).continuous.comp (continuous_const.prodMk (continuous_arc _ _ _))
  let e' : ℝ → ℝ → ℝ := fun t x ↦ 2 * ((u t x).re * (u' t x).re + (u t x).im * (u' t x).im)
  have dE (t : ℝ) (ht : T₀ < t) : HasDerivAt (fun t ↦ ∫ x in (-1 : ℝ)..1, ‖u t x‖ ^ 2)
      (∫ x in (-1 : ℝ)..1, e' t x) t := by
    refine hasDerivAt_int (f := fun t x ↦ ‖u t x‖ ^ 2) (f' := e') ht
      (fun t ht x ↦ Flow.hasDerivAt_sq_norm (du x t ht)) ?_ fun t _ ↦ (cu t).norm.pow 2
    exact continuousOn_const.mul (((Complex.continuous_re.comp_continuousOn ku).mul
      (Complex.continuous_re.comp_continuousOn ku')).add ((Complex.continuous_im.comp_continuousOn ku).mul
      (Complex.continuous_im.comp_continuousOn ku')))
  -- the lower bound for the derivative of the energy
  have low (t : ℝ) (ht : t ∈ Icc T (T + 1)) :
      0 ≤ (∫ x in (-1 : ℝ)..1, e' t x) + N ^ 2 / 2 * ∫ x in (-1 : ℝ)..1, ‖u t x‖ ^ 2 := by
    obtain ⟨b1, b2, b3⟩ := hb t ht
    have hθt : |θ t| ≤ |θ₀| := by
      simp only [θ]
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have parts := arc_parts h t (A := A t) hb₀ b1 (θ := θ t) (by linarith)
      (h1 t (hT.trans_le ht.1))
    set g₁ : ℝ → ℂ := fun x ↦ tr μ (pw 1 f) t (γ t x) with hg₁
    set g₂ : ℝ → ℂ := fun x ↦ tr μ (pw 2 f) t (γ t x) with hg₂
    have c0 : Continuous (u t) := cu t
    have c1 : Continuous g₁ := cv 1 t
    have c2 : Continuous g₂ := cv 2 t
    have cγ' : Continuous (γ' t) := by simp only [γ']; fun_prop
    have cc : Continuous fun x ↦ conj (u t x) := Complex.continuous_conj.comp c0
    have cre : Continuous fun x ↦ (conj (u t x) * g₂ x).re := Complex.continuous_re.comp (cc.mul c2)
    have cu' : Continuous (u' t) := (c2.div_const 2).add (cγ'.mul c1)
    have ce : Continuous (e' t) := continuous_const.mul
      (((Complex.continuous_re.comp c0).mul (Complex.continuous_re.comp cu')).add
        ((Complex.continuous_im.comp c0).mul (Complex.continuous_im.comp cu')))
    have i1 : IntervalIntegrable (fun x ↦ (conj (u t x) * g₂ x).re) volume (-1) 1 :=
      cre.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x ↦ 1 / 2 * ‖g₁ x‖ ^ 2) volume (-1) 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    have i3 : IntervalIntegrable (fun x ↦ 1 / (2 * b₀) * (‖u t x‖ * ‖g₁ x‖)) volume (-1) 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    have i4 : IntervalIntegrable (fun x ↦ N ^ 2 / 2 * ‖u t x‖ ^ 2) volume (-1) 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    have i5 : IntervalIntegrable (e' t) volume (-1) 1 := ce.intervalIntegrable _ _
    have key : 0 ≤ ∫ x in (-1 : ℝ)..1, (e' t x - (conj (u t x) * g₂ x).re + 1 / 2 * ‖g₁ x‖ ^ 2 -
        1 / (2 * b₀) * (‖u t x‖ * ‖g₁ x‖) + N ^ 2 / 2 * ‖u t x‖ ^ 2) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx1
      have n1 : ‖γ' t x‖ ≤ 2 * G + b₀ := by
        have q1 : ‖(A' t : ℂ)‖ ≤ G := by rw [Complex.norm_real]; exact b2
        have q2 : ‖(b' t : ℂ) * x * Complex.I‖ ≤ G := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) hx1).trans b3
        have q3 : ‖(θ₀ : ℂ) * (1 - x ^ 2)‖ ≤ b₀ := by
          have e : (θ₀ : ℂ) * (1 - x ^ 2) = ((θ₀ * (1 - x ^ 2) : ℝ) : ℂ) := by push_cast; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - x ^ 2)]
          have := mul_le_of_le_one_right (abs_nonneg θ₀) (by linarith [sq_nonneg x] : 1 - x ^ 2 ≤ 1)
          linarith [abs_nonneg θ₀]
        have q4 := norm_sub_le ((A' t : ℂ) + b' t * x * Complex.I) (θ₀ * (1 - x ^ 2))
        have q5 := norm_add_le (A' t : ℂ) (b' t * x * Complex.I)
        simp only [γ']
        linarith
      have e1 : e' t x = (conj (u t x) * g₂ x).re + 2 * (conj (u t x) * (γ' t x * g₁ x)).re := by
        have q1 : e' t x = 2 * (conj (u t x) * u' t x).re := by
          simp only [e']
          rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        have q2 : conj (u t x) * u' t x = conj (u t x) * g₂ x / 2 + conj (u t x) * (γ' t x * g₁ x) := by
          simp only [u', hg₁, hg₂]; ring
        rw [q1, q2, Complex.add_re, Complex.div_ofNat_re]
        ring
      have n2 : -((2 * G + b₀) * (‖u t x‖ * ‖g₁ x‖)) ≤ (conj (u t x) * (γ' t x * g₁ x)).re := by
        have q1 := (abs_le.mp (Complex.abs_re_le_norm (conj (u t x) * (γ' t x * g₁ x)))).1
        have q2 : ‖conj (u t x) * (γ' t x * g₁ x)‖ ≤ (2 * G + b₀) * (‖u t x‖ * ‖g₁ x‖) := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          calc _ = ‖γ' t x‖ * (‖u t x‖ * ‖g₁ x‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right n1 (by positivity)
        linarith
      have n3 : 0 ≤ (‖g₁ x‖ - N * ‖u t x‖) ^ 2 := sq_nonneg _
      have e2 : N * (‖u t x‖ * ‖g₁ x‖) = 1 / (2 * b₀) * (‖u t x‖ * ‖g₁ x‖) +
          2 * ((2 * G + b₀) * (‖u t x‖ * ‖g₁ x‖)) := by rw [hN, bendN]; ring
      rw [e1]
      nlinarith
    have j2 : ∫ x in (-1 : ℝ)..1, 1 / 2 * ‖g₁ x‖ ^ 2 = 1 / 2 * ∫ x in (-1 : ℝ)..1, ‖g₁ x‖ ^ 2 :=
      intervalIntegral.integral_const_mul _ _
    have j3 : ∫ x in (-1 : ℝ)..1, 1 / (2 * b₀) * (‖u t x‖ * ‖g₁ x‖) =
        1 / (2 * b₀) * ∫ x in (-1 : ℝ)..1, ‖u t x‖ * ‖g₁ x‖ := intervalIntegral.integral_const_mul _ _
    have j4 : ∫ x in (-1 : ℝ)..1, N ^ 2 / 2 * ‖u t x‖ ^ 2 =
        N ^ 2 / 2 * ∫ x in (-1 : ℝ)..1, ‖u t x‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    have parts' : (1 / 2) * (∫ x in (-1 : ℝ)..1, ‖g₁ x‖ ^ 2) -
        1 / (2 * b₀) * (∫ x in (-1 : ℝ)..1, ‖u t x‖ * ‖g₁ x‖) ≤
          ∫ x in (-1 : ℝ)..1, (conj (u t x) * g₂ x).re := parts
    rw [intervalIntegral.integral_add (((i5.sub i1).add i2).sub i3) i4,
      intervalIntegral.integral_sub ((i5.sub i1).add i2) i3,
      intervalIntegral.integral_add (i5.sub i1) i2, intervalIntegral.integral_sub i5 i1,
      j2, j3, j4] at key
    linarith
  -- the weighted energy increases
  let H : ℝ → ℝ := fun t ↦ Real.exp (N ^ 2 / 2 * t) * ∫ x in (-1 : ℝ)..1, ‖u t x‖ ^ 2
  have sub {t : ℝ} (ht : t ∈ Icc T (T + 1)) : T₀ < t := hT.trans_le ht.1
  have dH (t : ℝ) (ht : t ∈ Icc T (T + 1)) : HasDerivAt H (Real.exp (N ^ 2 / 2 * t) *
      ((∫ x in (-1 : ℝ)..1, e' t x) + N ^ 2 / 2 * ∫ x in (-1 : ℝ)..1, ‖u t x‖ ^ 2)) t := by
    have q1 : HasDerivAt (fun t : ℝ ↦ N ^ 2 / 2 * t) (N ^ 2 / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (N ^ 2 / 2)
    refine (q1.exp.mul (dE t (sub ht))).congr_deriv ?_
    ring
  have mono : MonotoneOn H (Icc T (T + 1)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht ↦ (dH t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (dH t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ mul_nonneg (Real.exp_pos _).le (low t (interior_subset ht))
  have fin := mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have e1 (x : ℝ) : u T x = tr μ f T (arc (A T) (b T) θ₀ x) := by
    simp only [u, γ, θ]; congr 2; ring
  have e2 (x : ℝ) : u (T + 1) x = tr μ f (T + 1) (arc (A (T + 1)) (b (T + 1)) 0 x) := by
    simp only [u, γ, θ]; congr 2; ring
  simp only [H, e1, e2] at fin
  have e3 : Real.exp (N ^ 2 / 2 * (T + 1)) = Real.exp (N ^ 2 / 2 * T) * Real.exp (N ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3, mul_assoc] at fin
  exact le_of_mul_le_mul_left fin (Real.exp_pos _)

/-! Cauchy's formula on the lens between two curved paths. -/

theorem log_neg_up {u : ℂ} (h : 0 < u.im) : Complex.log u - Complex.log (-u) = Real.pi * Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast
  ring

theorem log_neg_down {u : ℂ} (h : u.im < 0) :
    Complex.log u - Complex.log (-u) = -(Real.pi * Complex.I) := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast
  ring

/-- **Cauchy's formula on a lens.** -/
theorem lens_formula {F : ℂ → ℂ} (hF : Differentiable ℂ F) {A b θ : ℝ} {z : ℂ}
    (hp : ∀ x ∈ Icc (-1 : ℝ) 1, arc A b θ x - z ∈ Complex.slitPlane)
    (hm : ∀ x ∈ Icc (-1 : ℝ) 1, -(arc A b (-θ) x - z) ∈ Complex.slitPlane) (him : |z.im| < b) :
    2 * Real.pi * Complex.I * F z =
      (∫ x in (-1 : ℝ)..1, arcX b θ x * F (arc A b θ x) / (arc A b θ x - z)) -
        ∫ x in (-1 : ℝ)..1, arcX b (-θ) x * F (arc A b (-θ) x) / (arc A b (-θ) x - z) := by
  have hD : Differentiable ℂ (dslope F z) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
  obtain ⟨Q, hQ⟩ := hD.isExactOn_univ
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  -- one path
  have one (θ : ℝ) (hne : ∀ x ∈ Icc (-1 : ℝ) 1, arc A b θ x - z ≠ 0) :
      ∫ x in (-1 : ℝ)..1, arcX b θ x * F (arc A b θ x) / (arc A b θ x - z) =
        (Q (A + b * Complex.I) - Q (A - b * Complex.I)) +
          F z * ∫ x in (-1 : ℝ)..1, arcX b θ x / (arc A b θ x - z) := by
    have ca := continuous_arc A b θ
    have cx := continuous_arcX b θ
    have d (x : ℝ) : HasDerivAt (fun x ↦ Q (arc A b θ x))
        (dslope F z (arc A b θ x) * arcX b θ x) x :=
      (hQ _ (mem_univ _)).comp x (hasDerivAt_arc A b θ x)
    have cd : Continuous fun x ↦ dslope F z (arc A b θ x) * arcX b θ x :=
      (hD.continuous.comp ca).mul cx
    have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ d x)
      (cd.intervalIntegrable (-1) 1)
    rw [arc_right, arc_left] at i1
    have cq : ContinuousOn (fun x ↦ arcX b θ x / (arc A b θ x - z)) (uIcc (-1 : ℝ) 1) := by
      rw [uIcc_of_le le]
      exact cx.continuousOn.div (ca.sub continuous_const).continuousOn hne
    rw [← i1, ← cint_mul, ← cint_add (f := fun x ↦ dslope F z (arc A b θ x) * arcX b θ x)
      (g := fun x ↦ F z * (arcX b θ x / (arc A b θ x - z))) (cd.intervalIntegrable _ _)
      (continuousOn_const.mul cq).intervalIntegrable]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le le] at hx
    have h1 := sub_smul_dslope F z (arc A b θ x)
    rw [smul_eq_mul] at h1
    have h2 := hne x hx
    rw [← sub_eq_iff_eq_add, ← mul_div_assoc, div_sub_div_same, div_eq_iff h2]
    linear_combination -(arcX b θ x) * h1
  have np (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : arc A b θ x - z ≠ 0 := Complex.slitPlane_ne_zero (hp x hx)
  have nm (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : arc A b (-θ) x - z ≠ 0 :=
    neg_ne_zero.mp (Complex.slitPlane_ne_zero (hm x hx))
  have quotC (θ : ℝ) (hne : ∀ x ∈ Icc (-1 : ℝ) 1, arc A b θ x - z ≠ 0) :
      IntervalIntegrable (fun x ↦ arcX b θ x / (arc A b θ x - z)) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le le]
    exact (continuous_arcX b θ).continuousOn.div
      ((continuous_arc A b θ).sub continuous_const).continuousOn hne
  have l1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun x ↦ Complex.log (arc A b θ x - z)) (fun x hx ↦ by
      rw [uIcc_of_le le] at hx
      exact ((hasDerivAt_arc A b θ x).sub_const z).clog_real (hp x hx)) (quotC θ np)
  have l2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun x ↦ Complex.log (-(arc A b (-θ) x - z)))
    (f' := fun x ↦ arcX b (-θ) x / (arc A b (-θ) x - z)) (fun x hx ↦ by
      rw [uIcc_of_le le] at hx
      refine (((hasDerivAt_arc A b (-θ) x).sub_const z).neg.clog_real (hm x hx)).congr_deriv ?_
      exact neg_div_neg_eq _ _) (quotC (-θ) nm)
  have him' := abs_lt.mp him
  have u1 := log_neg_up (u := A + b * Complex.I - z) (by simp; linarith)
  have u2 := log_neg_down (u := A - b * Complex.I - z) (by simp; linarith)
  beta_reduce at l1 l2
  rw [arc_right, arc_left] at l1 l2
  rw [one θ np, one (-θ) nm, l1, l2]
  linear_combination -(F z) * u1 + F z * u2

/-- The points of the two paths stay away from the middle of the lens. -/
theorem lens_dist {A b θ σ : ℝ} (hθ : 0 < θ) (hθb : θ ≤ b) (hσ : σ = 1 ∨ σ = -1) {z : ℂ}
    (him : |z.im| ≤ b / 2) (hre : |z.re - A| ≤ θ / 8) (x : ℝ) :
    (σ : ℂ) * (arc A b (σ * θ) x - z) ∈ Complex.slitPlane ∧ θ / 4 ≤ ‖arc A b (σ * θ) x - z‖ := by
  have hb : 0 < b := hθ.trans_le hθb
  have hs2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hsa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set w := (σ : ℂ) * (arc A b (σ * θ) x - z) with hw
  have wre : w.re = θ * (1 - x ^ 2) - σ * (z.re - A) := by
    have e : arc A b (σ * θ) x = ((A + σ * θ * (1 - x ^ 2) : ℝ) : ℂ) + ((b * x : ℝ) : ℂ) * Complex.I := by
      rw [arc]; push_cast; ring
    rw [hw, Complex.re_ofReal_mul, Complex.sub_re, e, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.I_re]
    linear_combination θ * (1 - x ^ 2) * hs2
  have wim : w.im = σ * (b * x - z.im) := by
    have e : arc A b (σ * θ) x = ((A + σ * θ * (1 - x ^ 2) : ℝ) : ℂ) + ((b * x : ℝ) : ℂ) * Complex.I := by
      rw [arc]; push_cast; ring
    rw [hw, Complex.im_ofReal_mul, Complex.sub_im, e, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im]
    ring
  have wn : ‖w‖ = ‖arc A b (σ * θ) x - z‖ := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsa, one_mul]
  have s1 : |σ * (z.re - A)| ≤ θ / 8 := by rw [abs_mul, hsa, one_mul]; exact hre
  have s1 := abs_le.mp s1
  have near (h : |b * x - z.im| ≤ b / 4) : θ / 4 ≤ w.re := by
    have h1 : |b * x| ≤ 3 * b / 4 := by
      have := abs_sub_abs_le_abs_sub (b * x) z.im
      linarith
    rw [abs_mul, abs_of_pos hb] at h1
    have h2 : |x| ≤ 3 / 4 := by
      refine le_of_mul_le_mul_left ?_ hb
      linarith
    have h3 : x ^ 2 ≤ (3 / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h2 2
    rw [wre]
    nlinarith [s1.2]
  constructor
  · rw [Complex.mem_slitPlane_iff]
    by_cases h : w.im = 0
    · left
      have h1 : b * x - z.im = 0 := by
        rw [wim] at h
        refine (mul_eq_zero.mp h).resolve_left fun h2 ↦ ?_
        rw [h2] at hs2; norm_num at hs2
      have := near (by rw [h1, abs_zero]; positivity)
      linarith
    · exact Or.inr h
  · rw [← wn]
    rcases le_total |b * x - z.im| (b / 4) with h | h
    · exact (near h).trans (Complex.re_le_norm w)
    · have h1 := Complex.abs_im_le_norm w
      rw [wim, abs_mul, hsa, one_mul] at h1
      linarith

/-- **The bound inside of the lens.** -/
theorem lens_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {A b θ : ℝ} (hθ : 0 < θ) (hθb : θ ≤ b)
    {z : ℂ} (him : |z.im| ≤ b / 2) (hre : |z.re - A| ≤ θ / 8) :
    ‖F z‖ ≤ 2 * b / θ * ((∫ x in (-1 : ℝ)..1, ‖F (arc A b θ x)‖) +
      ∫ x in (-1 : ℝ)..1, ‖F (arc A b (-θ) x)‖) := by
  have hb : 0 < b := hθ.trans_le hθb
  have hπ := Real.pi_gt_three
  have dp := lens_dist (A := A) hθ hθb (σ := 1) (Or.inl rfl) him hre
  have dm := lens_dist (A := A) hθ hθb (σ := -1) (Or.inr rfl) him hre
  simp only [one_mul, Complex.ofReal_one, neg_mul, Complex.ofReal_neg] at dp dm
  have key := lens_formula hF (fun x _ ↦ (dp x).1) (fun x _ ↦ (dm x).1) (by linarith)
  have side (θ' : ℝ) (h1 : |θ'| = θ) (h2 : ∀ x ∈ Icc (-1 : ℝ) 1, θ / 4 ≤ ‖arc A b θ' x - z‖) :
      ‖∫ x in (-1 : ℝ)..1, arcX b θ' x * F (arc A b θ' x) / (arc A b θ' x - z)‖ ≤
        12 * b / θ * ∫ x in (-1 : ℝ)..1, ‖F (arc A b θ' x)‖ := by
    have cF : Continuous fun x ↦ F (arc A b θ' x) := hF.continuous.comp (continuous_arc A b θ')
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun x hx ↦ ?_) ((cF.norm.const_mul _).intervalIntegrable _ _)
    have hx' := Ioc_subset_Icc_self hx
    have h3 := h2 x hx'
    have h4 : ‖arcX b θ' x‖ ≤ 3 * b := by
      rw [arcX]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, h1,
        abs_of_pos hb]
      have hx1 : |x| ≤ 1 := abs_le.mpr hx'
      have := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * θ) hx1
      linarith
    have h5 : 0 < ‖arc A b θ' x - z‖ := by linarith
    rw [norm_div, norm_mul, div_le_iff₀ h5]
    calc _ ≤ 3 * b * ‖F (arc A b θ' x)‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ = 12 * b / θ * ‖F (arc A b θ' x)‖ * (θ / 4) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have s1 := side θ (abs_of_pos hθ) fun x _ ↦ (dp x).2
  have s2 := side (-θ) (by rw [abs_neg, abs_of_pos hθ]) fun x _ ↦ (dm x).2
  have k1 := congrArg norm key
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at k1
  have k2 := (norm_sub_le _ _).trans (add_le_add s1 s2)
  rw [← k1] at k2
  have k3 : 6 * ‖F z‖ ≤ 2 * Real.pi * ‖F z‖ := by
    refine mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have k4 : 12 * b / θ = 6 * (2 * b / θ) := by ring
  rw [k4] at k2
  linarith

theorem Dens.kernel_le (h : Dens μ f K) {M T : ℝ} {z : ℂ} {x : ℝ} (hx : K < |x| → f x = 0)
    (hT : |T| ≤ M) (hz : ‖z‖ ≤ M) : ‖Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x‖ ≤
      Real.exp (M * (K ^ 2 / 2) + M * K) * |f x| := by
  have hM : 0 ≤ M := (abs_nonneg T).trans hT
  have hK := h.nonneg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h1 : K < |x|
  · simp [hx h1]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [norm_kernel]
  refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
  · have h2 : x ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (not_lt.mp h1) 2
    calc T * (x ^ 2 / 2) ≤ |T| * (x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self T) (by positivity)
      _ ≤ M * (K ^ 2 / 2) := by gcongr
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm z).trans hz) (not_lt.mp h1) (abs_nonneg _) hM

/-- The transform of a density is entire. -/
theorem Dens.differentiable (h : Dens μ f K) (T : ℝ) : Differentiable ℂ (tr μ f T) := by
  intro z
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := z)
    (s := Metric.ball z 1) (F := fun z (x : ℝ) ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * f x)
    (F' := fun z (x : ℝ) ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) * Two.pw 1 f x)
    (bound := fun x ↦ Real.exp (max |T| (‖z‖ + 1) * (K ^ 2 / 2) + max |T| (‖z‖ + 1) * K) *
      |Two.pw 1 f x|)
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun w ↦ h.meas T w)
    (h.integrable T z) ((h.pw 1).meas T z) ?_ (((h.pw 1).int.abs).const_mul _) ?_
  · exact this.2.differentiableAt
  · filter_upwards [(h.pw 1).out] with x hx w hw
    have h1 : ‖w‖ ≤ ‖z‖ + 1 := by
      have h2 := norm_le_norm_add_norm_sub' w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    exact (h.pw 1).kernel_le hx (le_max_left _ _) (h1.trans (le_max_right _ _))
  · refine Eventually.of_forall fun x w _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ ((T * (x ^ 2 / 2) : ℝ) : ℂ) + z * x) x w := by
      simpa using ((hasDerivAt_id w).mul_const (x : ℂ)).const_add ((T * (x ^ 2 / 2) : ℝ) : ℂ)
    refine (h1.cexp.mul_const (f x : ℂ)).congr_deriv ?_
    simp only [Two.pw]; push_cast; ring

/-- **The transform near the segment** is bounded by the energy one unit of time later. -/
theorem near_segment (h : Dens μ f K) {A A' b b' : ℝ → ℝ} {T₀ T b₀ b₁ G : ℝ} (hT : T₀ < T)
    (dA : ∀ t, T₀ < t → HasDerivAt A (A' t) t) (db : ∀ t, T₀ < t → HasDerivAt b (b' t) t)
    (cA : ContinuousOn A' (Ioi T₀)) (cb : ContinuousOn b' (Ioi T₀))
    (h1 : ∀ t, T₀ < t → tr μ f t (A t + b t * Complex.I) = 0) (hb₀ : 0 < b₀) (hb₁ : b T ≤ b₁)
    (hb : ∀ t ∈ Icc T (T + 1), b₀ ≤ b t ∧ |A' t| ≤ G ∧ |b' t| ≤ G) {z : ℂ}
    (him : |z.im| ≤ b₀ / 2) (hre : |z.re - A T| ≤ b₀ / 32) :
    ‖tr μ f T z‖ ^ 2 ≤ (8 * b₁ / b₀) ^ 2 * 8 * Real.exp (bendN b₀ G ^ 2 / 2) *
      ∫ x in (-1 : ℝ)..1, ‖tr μ f (T + 1) (arc (A (T + 1)) (b (T + 1)) 0 x)‖ ^ 2 := by
  have hbT := (hb T ⟨le_rfl, by linarith⟩).1
  have hbT0 : 0 < b T := hb₀.trans_le hbT
  have hF := h.differentiable T
  have key := lens_bound hF (A := A T) (b := b T) (θ := b₀ / 4) (by positivity) (by linarith)
    (him.trans (by linarith)) (hre.trans (by linarith))
  have q (θ : ℝ) (hθ : 4 * |θ| ≤ b₀) := bent_energy h hT dA db cA cb h1 hb₀ hb hθ
  have e1 := q (b₀ / 4) (by rw [abs_of_pos (by positivity)]; linarith)
  have e2 := q (-(b₀ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have s1 := sq_int_le (hF.continuous.comp (continuous_arc (A T) (b T) (b₀ / 4)))
  have s2 := sq_int_le (hF.continuous.comp (continuous_arc (A T) (b T) (-(b₀ / 4))))
  simp only [Function.comp_apply] at s1 s2
  set X := ∫ x in (-1 : ℝ)..1, ‖tr μ f T (arc (A T) (b T) (b₀ / 4) x)‖ with hX
  set Y := ∫ x in (-1 : ℝ)..1, ‖tr μ f T (arc (A T) (b T) (-(b₀ / 4)) x)‖ with hY
  set E := Real.exp (bendN b₀ G ^ 2 / 2) *
    ∫ x in (-1 : ℝ)..1, ‖tr μ f (T + 1) (arc (A (T + 1)) (b (T + 1)) 0 x)‖ ^ 2 with hE
  have hXY : (X + Y) ^ 2 ≤ 8 * E := by nlinarith [sq_nonneg (X - Y)]
  have c1 : 2 * b T / (b₀ / 4) ≤ 8 * b₁ / b₀ := by
    rw [div_le_div_iff₀ (by positivity) hb₀]
    nlinarith
  calc _ ≤ (2 * b T / (b₀ / 4) * (X + Y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = (2 * b T / (b₀ / 4)) ^ 2 * (X + Y) ^ 2 := mul_pow _ _ _
    _ ≤ (8 * b₁ / b₀) ^ 2 * (8 * E) := by gcongr
    _ = _ := by rw [hE]; ring

end MMSE.Two
