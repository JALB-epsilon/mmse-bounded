import Two.Trans
import Two.Flow

/-! The transform on a moving vertical segment between two conjugate zeros, in a quadratic gauge,
is a flow on `[-1, 1]`. The gauge `c`, `e` is free. With `c = b'` and `e = A'` the first order
terms vanish. -/

noncomputable section
open MeasureTheory Set Real Filter Topology

namespace MMSE.Two

/-- A moving segment with center `A`, half length `b` and gauge `c`, `e`. -/
structure Seg (A A' b b' c c' e e' : ℝ → ℝ) (T₀ : ℝ) : Prop where
  pos : ∀ T, T₀ < T → 0 < b T
  dA : ∀ T, T₀ < T → HasDerivAt A (A' T) T
  db : ∀ T, T₀ < T → HasDerivAt b (b' T) T
  dc : ∀ T, T₀ < T → HasDerivAt c (c' T) T
  de : ∀ T, T₀ < T → HasDerivAt e (e' T) T
  cA : ContinuousOn A' (Ioi T₀)
  cb : ContinuousOn b' (Ioi T₀)
  cc : ContinuousOn c' (Ioi T₀)
  ce : ContinuousOn e' (Ioi T₀)

theorem pw_pw (i j : ℕ) (f : ℝ → ℝ) : pw i (pw j f) = pw (i + j) f := by
  funext x; simp only [pw]; ring

section defs
variable (μ : Measure ℝ) (f : ℝ → ℝ) (A A' b b' c c' e e' : ℝ → ℝ)

/-- The point of the segment. -/
def point (T x : ℝ) : ℂ := A T + b T * x * Complex.I

/-- The gauge. -/
def gauge (T x : ℝ) : ℂ := b T * c T * x ^ 2 / 2 - b T * e T * x * Complex.I

/-- The slope of the gauge. -/
def gaugeX (T x : ℝ) : ℂ := b T * c T * x - b T * e T * Complex.I

/-- The time derivative of the gauge. -/
def gaugeT (T x : ℝ) : ℂ :=
  (b' T * c T + b T * c' T) * x ^ 2 / 2 - (b' T * e T + b T * e' T) * x * Complex.I

/-- The transform on the segment. -/
def seg (T x : ℝ) : ℂ := Complex.exp (-gauge b c e T x) * tr μ f T (point A b T x)

def segX (T x : ℝ) : ℂ := Complex.exp (-gauge b c e T x) *
  (-gaugeX b c e T x * tr μ f T (point A b T x) +
    b T * Complex.I * tr μ (pw 1 f) T (point A b T x))

def segXX (T x : ℝ) : ℂ := Complex.exp (-gauge b c e T x) *
  ((gaugeX b c e T x ^ 2 - b T * c T) * tr μ f T (point A b T x) -
    2 * gaugeX b c e T x * (b T * Complex.I) * tr μ (pw 1 f) T (point A b T x) -
    b T ^ 2 * tr μ (pw 2 f) T (point A b T x))

def segT (T x : ℝ) : ℂ := Complex.exp (-gauge b c e T x) *
  (-gaugeT b b' c c' e e' T x * tr μ f T (point A b T x) + tr μ (pw 2 f) T (point A b T x) / 2 +
    (A' T + b' T * x * Complex.I) * tr μ (pw 1 f) T (point A b T x))

/-- The diffusion coefficient. -/
def diff (T : ℝ) : ℝ := 1 / (2 * b T ^ 2)

/-- The common rate. -/
def rate (T : ℝ) : ℝ := -(e T ^ 2) / 2 - diff b T * (b T * c T)

/-- The first order coefficients. -/
def lag (u u' b : ℝ → ℝ) (T : ℝ) : ℝ := (u' T - u T) / b T

/-- The potential. -/
def pot (T x : ℝ) : ℂ := c T ^ 2 * x ^ 2 / 2 - c T * e T * x * Complex.I -
  gaugeT b b' c c' e e' T x + (lag c b' b T * x - lag e A' b T * Complex.I) * gaugeX b c e T x

/-- The size of the potential. -/
def potBound (T : ℝ) : ℝ := b T * (|c' T| + |e' T|) +
  2 * b T * (|lag c b' b T| + |lag e A' b T|) * (|c T| + |e T|)

end defs

variable {μ : Measure ℝ} {f : ℝ → ℝ} {K T₀ : ℝ} {A A' b b' c c' e e' : ℝ → ℝ}

theorem norm_pot_le (h : Seg A A' b b' c c' e e' T₀) {T x : ℝ} (hT : T₀ < T)
    (hx : x ∈ Icc (-1 : ℝ) 1) : ‖pot A' b b' c c' e e' T x‖ ≤ potBound A' b b' c c' e e' T := by
  have hb := h.pos T hT
  set q₁ := lag c b' b T with hq₁
  set q₂ := lag e A' b T with hq₂
  have e1 : b' T = c T + b T * q₁ := by rw [hq₁, lag]; field_simp; ring
  have e2 : pot A' b b' c c' e e' T x =
      ((-(b T * (q₁ * c T + c' T)) * x ^ 2 / 2 : ℝ) : ℂ) +
        ((b T * (q₁ * e T + e' T) * x : ℝ) : ℂ) * Complex.I +
        ((q₁ * x : ℝ) - (q₂ : ℝ) * Complex.I) * (((b T * c T * x : ℝ) : ℂ) - (b T * e T : ℝ) * Complex.I) := by
    rw [pot, gaugeT, gaugeX, ← hq₁, ← hq₂, e1]
    push_cast
    ring
  have hx1 : |x| ≤ 1 := abs_le.mpr hx
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx1
  have nI (u v : ℝ) : ‖(u : ℂ) - (v : ℂ) * Complex.I‖ ≤ |u| + |v| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    exact le_rfl
  have s1 : ‖((-(b T * (q₁ * c T + c' T)) * x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ b T * (|q₁| * |c T| + |c' T|) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hb,
      abs_of_nonneg (sq_nonneg x), abs_two]
    have t1 : |q₁ * c T + c' T| ≤ |q₁| * |c T| + |c' T| := by
      rw [← abs_mul]; exact abs_add_le _ _
    have t2 : b T * |q₁ * c T + c' T| * x ^ 2 ≤ b T * (|q₁| * |c T| + |c' T|) * 1 := by gcongr
    have t3 : 0 ≤ b T * (|q₁| * |c T| + |c' T|) := by positivity
    linarith
  have s2 : ‖((b T * (q₁ * e T + e' T) * x : ℝ) : ℂ) * Complex.I‖ ≤ b T * (|q₁| * |e T| + |e' T|) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hb]
    have t1 : |q₁ * e T + e' T| ≤ |q₁| * |e T| + |e' T| := by
      rw [← abs_mul]; exact abs_add_le _ _
    calc _ ≤ b T * (|q₁| * |e T| + |e' T|) * 1 := by gcongr
      _ = _ := mul_one _
  have s3 : ‖(((q₁ * x : ℝ) : ℂ) - (q₂ : ℝ) * Complex.I) *
      (((b T * c T * x : ℝ) : ℂ) - (b T * e T : ℝ) * Complex.I)‖ ≤
        (|q₁| + |q₂|) * (b T * (|c T| + |e T|)) := by
    rw [norm_mul]
    refine mul_le_mul ((nI _ _).trans ?_) ((nI _ _).trans ?_) (norm_nonneg _) (by positivity)
    · rw [abs_mul]
      have := mul_le_of_le_one_right (abs_nonneg q₁) hx1
      linarith
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb]
      have := mul_le_of_le_one_right (by positivity : 0 ≤ b T * |c T|) hx1
      linarith
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add s1 s2)) s3).trans ?_)
  rw [potBound, ← hq₁, ← hq₂]
  have t4 : 0 ≤ b T * (|q₂| * (|c T| + |e T|)) := by positivity
  linarith

theorem hasDerivAt_tr_space (h : Dens μ f K) (T x : ℝ) :
    HasDerivAt (fun x ↦ tr μ f T (point A b T x))
      (b T * Complex.I * tr μ (pw 1 f) T (point A b T x)) x := by
  have h1 (t : ℝ) : HasDerivAt (fun x ↦ point A b T x) (b T * Complex.I) t := by
    unfold point
    refine ((((hasDerivAt_id t).ofReal_comp.const_mul (b T : ℂ)).mul_const Complex.I).const_add
      (A T : ℂ)).congr_deriv ?_
    push_cast; ring
  have h2 := h.hasDerivAt (τ := fun _ ↦ T) (τ' := fun _ ↦ 0) (γ := fun x ↦ point A b T x)
    (γ' := fun _ ↦ b T * Complex.I) (sub_one_lt x) (fun t _ ↦ hasDerivAt_const t T)
    (fun t _ ↦ h1 t) continuousOn_const continuousOn_const
  refine h2.congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_exp_gauge (T x : ℝ) : HasDerivAt (fun x ↦ Complex.exp (-gauge b c e T x))
    (Complex.exp (-gauge b c e T x) * -gaugeX b c e T x) x := by
  refine HasDerivAt.cexp ?_
  unfold gauge gaugeX
  have h1 := (hasDerivAt_id x).ofReal_comp
  refine ((((h1.pow 2).const_mul (b T * c T : ℂ)).div_const 2).sub
    ((h1.const_mul (b T * e T : ℂ)).mul_const Complex.I)).neg.congr_deriv ?_
  simp only [id_eq]
  push_cast
  ring

theorem hasDerivAt_gaugeX (T x : ℝ) :
    HasDerivAt (fun x ↦ gaugeX b c e T x) (b T * c T) x := by
  unfold gaugeX
  refine (((hasDerivAt_id x).ofReal_comp.const_mul (b T * c T : ℂ)).sub_const _).congr_deriv ?_
  push_cast; ring

/-- **The transform on a moving segment is a flow.** -/
theorem seg_flow (h : Seg A A' b b' c c' e e' T₀) (hf : Dens μ f K)
    (hr : ∀ T, T₀ < T → tr μ f T (A T + b T * Complex.I) = 0)
    (hl : ∀ T, T₀ < T → tr μ f T (A T - b T * Complex.I) = 0) :
    Flow (seg μ f A b c e) (segT μ f A A' b b' c c' e e') (segX μ f A b c e) (segXX μ f A b c e)
      (pot A' b b' c c' e e') (diff b) (rate b c e) (lag c b' b) (lag e A' b)
      (potBound A' b b' c c' e e') T₀ := by
  have on {u u' : ℝ → ℝ} (hu : ∀ T, T₀ < T → HasDerivAt u (u' T) T) : ContinuousOn u (Ioi T₀) :=
    fun T hT ↦ (hu T hT).continuousAt.continuousWithinAt
  have k {u : ℝ → ℝ} (hu : ContinuousOn u (Ioi T₀)) :
      ContinuousOn (fun q : ℝ × ℝ ↦ ((u q.1 : ℝ) : ℂ)) (Ioi T₀ ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn (hu.comp continuousOn_fst fun q hq ↦ hq.1)
  have kx : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.2 : ℝ) : ℂ)) (Ioi T₀ ×ˢ univ) := by fun_prop
  have kA := k (on h.dA)
  have kb := k (on h.db)
  have kc := k (on h.dc)
  have ke := k (on h.de)
  have kA' := k h.cA
  have kb' := k h.cb
  have kc' := k h.cc
  have ke' := k h.ce
  have kI : ContinuousOn (fun _ : ℝ × ℝ ↦ Complex.I) (Ioi T₀ ×ˢ univ) := continuousOn_const
  have kp : ContinuousOn (fun q : ℝ × ℝ ↦ point A b q.1 q.2) (Ioi T₀ ×ˢ univ) :=
    kA.add ((kb.mul kx).mul kI)
  have ktr {g : ℝ → ℝ} (hg : Dens μ g K) :
      ContinuousOn (fun q : ℝ × ℝ ↦ tr μ g q.1 (point A b q.1 q.2)) (Ioi T₀ ×ˢ univ) :=
    hg.continuous.comp_continuousOn (continuousOn_fst.prodMk kp)
  have kg : ContinuousOn (fun q : ℝ × ℝ ↦ Complex.exp (-gauge b c e q.1 q.2)) (Ioi T₀ ×ˢ univ) :=
    Complex.continuous_exp.comp_continuousOn ((((kb.mul kc).mul (kx.pow 2)).div_const 2).sub
      (((kb.mul ke).mul kx).mul kI)).neg
  have kgT : ContinuousOn (fun q : ℝ × ℝ ↦ gaugeT b b' c c' e e' q.1 q.2) (Ioi T₀ ×ˢ univ) :=
    ((((kb'.mul kc).add (kb.mul kc')).mul (kx.pow 2)).div_const 2).sub
      ((((kb'.mul ke).add (kb.mul ke')).mul kx).mul kI)
  have sp {j : ℕ} (T x : ℝ) : HasDerivAt (fun x ↦ tr μ (pw j f) T (point A b T x))
      (b T * Complex.I * tr μ (pw (1 + j) f) T (point A b T x)) x := by
    rw [← pw_pw]; exact hasDerivAt_tr_space (hf.pw j) T x
  have p0 : pw 0 f = f := by funext x; simp [pw]
  have ctr {g : ℝ → ℝ} (hg : Dens μ g K) (T : ℝ) : Continuous fun x ↦ tr μ g T (point A b T x) :=
    hg.continuous.comp (continuous_const.prodMk
      (by fun_prop : Continuous fun x : ℝ ↦ (A T + b T * x * Complex.I : ℂ)))
  refine ⟨fun T hT x ↦ ?_, fun T hT x ↦ ?_, fun T hT x ↦ ?_, ?_, ?_, fun T hT ↦ ?_, fun T hT ↦ ?_,
    fun T hT x ↦ ?_, fun T hT x hx ↦ norm_pot_le h hT hx, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · -- time
    have d1 : HasDerivAt (fun t ↦ -gauge b c e t x) (-gaugeT b b' c c' e e' T x) T := by
      unfold gauge gaugeT
      have hb := (h.db T hT).ofReal_comp
      have hc := (h.dc T hT).ofReal_comp
      have he := (h.de T hT).ofReal_comp
      refine ((((hb.mul hc).mul_const (x ^ 2 : ℂ)).div_const 2).sub
        (((hb.mul he).mul_const (x : ℂ)).mul_const Complex.I)).neg.congr_deriv ?_
      ring
    have d2 := hf.hasDerivAt (τ := fun t ↦ t) (τ' := fun _ ↦ 1) (γ := fun t ↦ point A b t x)
      (γ' := fun t ↦ A' t + b' t * x * Complex.I) hT (fun t _ ↦ hasDerivAt_id t)
      (fun t ht ↦ (h.dA t ht).ofReal_comp.add
        (((h.db t ht).ofReal_comp.mul_const (x : ℂ)).mul_const Complex.I)) continuousOn_const
      ((Complex.continuous_ofReal.comp_continuousOn h.cA).add
        (((Complex.continuous_ofReal.comp_continuousOn h.cb).mul continuousOn_const).mul
          continuousOn_const))
    refine (d1.cexp.mul d2).congr_deriv ?_
    rw [segT]
    push_cast
    ring
  · -- space
    refine ((hasDerivAt_exp_gauge T x).mul (hasDerivAt_tr_space hf T x)).congr_deriv ?_
    rw [segX]
    ring
  · -- second space derivative
    have d1 := ((hasDerivAt_gaugeX (b := b) (c := c) (e := e) T x).neg.mul
      (hasDerivAt_tr_space (A := A) (b := b) hf T x)).add ((sp (j := 1) T x).const_mul (b T * Complex.I))
    refine ((hasDerivAt_exp_gauge T x).mul d1).congr_deriv ?_
    rw [segXX]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    linear_combination (Complex.exp (-gauge b c e T x) * b T ^ 2 *
      tr μ (pw 2 f) T (point A b T x)) * Complex.I_sq
  · exact kg.mul (ktr hf)
  · exact kg.mul (((kgT.neg.mul (ktr hf)).add ((ktr (hf.pw 2)).div_const 2)).add
      ((kA'.add ((kb'.mul kx).mul kI)).mul (ktr (hf.pw 1))))
  · have c0 := ctr hf T
    have c1 := ctr (hf.pw 1) T
    have c2 := ctr (hf.pw 2) T
    unfold segXX gauge gaugeX
    fun_prop
  · unfold pot gaugeT gaugeX
    fun_prop
  · -- the equation
    have hb := (h.pos T hT).ne'
    have hκ : (2 * (diff b T : ℝ) * (b T : ℝ) ^ 2 : ℂ) = 1 := by
      have : 2 * diff b T * b T ^ 2 = 1 := by rw [diff]; field_simp
      exact_mod_cast this
    have e1 : (b' T : ℂ) = c T + b T * (lag c b' b T : ℝ) := by
      have : b' T = c T + b T * lag c b' b T := by rw [lag]; field_simp; ring
      exact_mod_cast this
    have e2 : (A' T : ℂ) = e T + b T * (lag e A' b T : ℝ) := by
      have : A' T = e T + b T * lag e A' b T := by rw [lag]; field_simp; ring
      exact_mod_cast this
    rw [segT, segXX, segX, seg, pot, gaugeX, rate]
    push_cast
    generalize gaugeT b b' c c' e e' T x = G
    generalize Complex.exp (-gauge b c e T x) = X
    generalize tr μ f T (point A b T x) = F
    generalize tr μ (pw 1 f) T (point A b T x) = F₁
    generalize tr μ (pw 2 f) T (point A b T x) = F₂
    linear_combination X * (-F₂ / 2 * hκ + F₁ * (e2 + x * Complex.I * e1 +
      (e T + b T * (lag e A' b T : ℝ)) * Complex.I_sq -
      (c T * x * Complex.I - e T * Complex.I ^ 2) * hκ) +
      F * ((c T * x - e T * Complex.I) ^ 2 / 2 * hκ + e T ^ 2 / 2 * Complex.I_sq))
  · have : point A b T 1 = A T + b T * Complex.I := by simp [point]
    rw [seg, this, hr T hT, mul_zero]
  · have : point A b T (-1) = A T - b T * Complex.I := by simp [point, sub_eq_add_neg]
    rw [seg, this, hl T hT, mul_zero]

end MMSE.Two
