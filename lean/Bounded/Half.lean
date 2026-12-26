import Bounded.Chain
import Bounded.Path
import Bounded.Common

/-! The two halves of the solution during a passage. A half is described with its own
orientation, so that the second one is obtained by a reflection. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

/-- Multiplication by an exponential changes the drift. -/
theorem Heat.twist_drift {g : ℂ → ℂ → ℂ} {a a₀ κ : ℂ} (hg : Heat g a a₀ univ univ) :
    Heat (fun t z ↦ Complex.exp (κ * z) * g t z) (a - κ) (κ ^ 2 / 2 - a * κ + a₀) univ univ := by
  have hd (t z : ℂ) : HasDerivAt (g t) (deriv (g t) z) z :=
    ((differentiableOn_univ.mp (hg.joint.space t trivial)) z).hasDerivAt
  have hd' (t z : ℂ) : HasDerivAt (deriv (g t)) (deriv (deriv (g t)) z) z :=
    ((differentiableOn_univ.mp ((hg.deriv_space isOpen_univ isOpen_univ).joint.space t trivial))
      z).hasDerivAt
  have h1 (t z : ℂ) : HasDerivAt (fun z ↦ Complex.exp (κ * z) * g t z)
      (Complex.exp (κ * z) * (κ * g t z + deriv (g t) z)) z :=
    hasDerivAt_exp_mul' (hd t z)
  have h2 (t : ℂ) : deriv (fun z ↦ Complex.exp (κ * z) * g t z) =
      fun z ↦ Complex.exp (κ * z) * (κ * g t z + deriv (g t) z) := funext fun z ↦ (h1 t z).deriv
  have h3 (t z : ℂ) : HasDerivAt (fun z ↦ Complex.exp (κ * z) * (κ * g t z + deriv (g t) z))
      (Complex.exp (κ * z) * (κ * (κ * g t z + deriv (g t) z) +
        (κ * deriv (g t) z + deriv (deriv (g t)) z))) z :=
    hasDerivAt_exp_mul' (((hd t z).const_mul κ).add (hd' t z))
  refine ⟨⟨?_, fun z _ ↦ (hg.joint.time z trivial).const_mul _, fun t _ z _ ↦
    (h1 t z).differentiableAt.differentiableWithinAt⟩, fun t _ z _ ↦ ?_⟩
  · have : Continuous fun w : ℂ × ℂ ↦ Complex.exp (κ * w.2) := by fun_prop
    exact this.continuousOn.mul hg.joint.cont
  · rw [h2, (h3 t z).deriv, deriv_const_mul _
      ((hg.joint.time z trivial).differentiableAt univ_mem), hg.eq t trivial z trivial]
    ring
where
  hasDerivAt_exp_mul' {h : ℂ → ℂ} {κ h' z : ℂ} (hh : HasDerivAt h h' z) :
      HasDerivAt (fun z ↦ Complex.exp (κ * z) * h z) (Complex.exp (κ * z) * (κ * h z + h')) z :=
    ((((hasDerivAt_id z).const_mul κ).cexp).mul hh).congr_deriv (by simp only [id]; ring)

/-- Bounds for one half during a passage of scale `R`, with cost `N`. -/
structure Half (k c κ A J E R N : ℝ) (g : ℂ → ℂ → ℂ) : Prop where
  heat : Heat g k 0 univ univ
  symm : ∀ (t : ℝ) (u : ℂ), g t (conj u) = conj (g t u)
  up : ∀ t ∈ Icc 0 (J * R), ∀ u : ℂ, -(c * t) ≤ u.re → u.re ≤ A * R → ‖g t u‖ ≤ exp N
  low : ∀ t ∈ Icc 0 (J * R), ∀ p : ℝ, exp (-N) ≤ (g t p).re
  opp : ∀ t ∈ Icc 0 (J * R), ∀ u : ℂ, u.re ≤ 0 →
    ‖Complex.exp (2 * k * u) * g t u‖ ≤ exp (N + κ * u.re)
  back : ∀ s ∈ Icc 0 (J * R), ∀ r : ℝ, 0 < r → s ≤ r → ∀ u : ℂ, k * s ≤ u.re → u.re ≤ A * R →
    ∃ y : ℝ, |y - u.im| ≤ r ∧ ‖g 0 u‖ ≤ ‖g s ⟨u.re - k * s, y⟩‖ + 2 * exp (N - r / 2)
  total : ∀ t ∈ Icc 0 (J * R), ∀ u : ℂ, ‖g t u‖ ≤ exp (E * (‖u‖ + R))

/-- Reflection of the space variable. -/
def refl (g : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ := g t (-z)

/-- The solution. The second half is reflected. -/
def both (k : ℝ) (g G : ℂ → ℂ → ℂ) (t u : ℂ) : ℂ :=
  Complex.exp (k * u) * g t u + Complex.exp (-k * u) * refl G t u

/-- The solution without the exponential of the first half. -/
def solo (k : ℝ) (g G : ℂ → ℂ → ℂ) (t u : ℂ) : ℂ :=
  g t u + Complex.exp (-2 * k * u) * refl G t u

variable {k c κ A J E R N : ℝ} {g G : ℂ → ℂ → ℂ}

theorem both_neg (t u : ℂ) : both k G g t (-u) = both k g G t u := by
  simp only [both, refl, neg_neg, mul_neg, neg_mul]
  ring

theorem both_eq (t u : ℂ) : both k g G t u = Complex.exp (k * u) * solo k g G t u := by
  simp only [both, solo]
  rw [mul_add, ← mul_assoc, ← Complex.exp_add]
  congr 3
  ring

theorem solo_eq_zero {t u : ℂ} (h : both k g G t u = 0) : solo k g G t u = 0 := by
  rw [both_eq] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

namespace Half

theorem diff (h : Half k c κ A J E R N g) (t : ℂ) : Differentiable ℂ (g t) :=
  differentiableOn_univ.mp (h.heat.joint.space t trivial)

theorem heat_refl (h : Half k c κ A J E R N g) : Heat (refl g) (-k) 0 univ univ := h.heat.reflect

theorem heat_both (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) :
    Heat (both k g G) 0 (-((k : ℂ) ^ 2 / 2)) univ univ := by
  have h1 := h.heat.twist isOpen_univ
  have h2 := h'.heat_refl.twist isOpen_univ
  rw [neg_sq] at h2
  exact h1.add h2 isOpen_univ isOpen_univ

theorem heat_solo (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) :
    Heat (solo k g G) k 0 univ univ := by
  have h2 := h'.heat_refl.twist_drift (κ := -2 * k)
  rw [show (-k - -2 * k : ℂ) = k by ring,
    show ((-2 * k : ℂ) ^ 2 / 2 - -k * (-2 * k) + 0) = 0 by ring] at h2
  exact h.heat.add h2 isOpen_univ isOpen_univ

theorem both_symm (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) (t : ℝ) (u : ℂ) :
    both k g G t (conj u) = conj (both k g G t u) := by
  simp only [both, refl, map_add, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_neg]
  rw [h.symm, ← map_neg, h'.symm]

/-- A zero after the reflection that keeps the height. -/
theorem both_swap (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) {t : ℝ} {u : ℂ}
    (h0 : both k g G t u = 0) : both k G g t (-conj u) = 0 := by
  rw [both_neg, h.both_symm h', h0, map_zero]

theorem norm_solo_le (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) {t : ℝ} (ht : t ∈ Icc 0 (J * R)) {u : ℂ} (hu : 0 ≤ u.re) (hu' : u.re ≤ A * R) :
    ‖solo k g G t u‖ ≤ exp (N + 1) := by
  have h1 := h.up t ht u (by nlinarith [mul_nonneg hc ht.1]) hu'
  have h2 := h'.opp t ht (-u) (by simpa using hu)
  have h3 : ‖Complex.exp (-2 * k * u) * refl G t u‖ ≤ exp N := by
    rw [show (-2 * k * u : ℂ) = 2 * k * -u by ring]
    refine h2.trans (exp_le_exp.mpr ?_)
    rw [Complex.neg_re]
    nlinarith
  calc _ ≤ exp N + exp N := (norm_add_le _ _).trans (add_le_add h1 h3)
    _ = 2 * exp N := by ring
    _ ≤ exp 1 * exp N := mul_le_mul_of_nonneg_right (by linarith [exp_one_gt_d9]) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_comm]

theorem le_solo (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) {t : ℝ}
    (ht : t ∈ Icc 0 (J * R)) (p : ℝ) : exp (-N) ≤ ‖solo k g G t p‖ := by
  have h1 := h.low t ht p
  have h2 := (exp_pos _).le.trans (h'.low t ht (-p))
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have e : (Complex.exp (-2 * k * p) * refl G t p).re = exp (-2 * k * p) * (G t (-p : ℝ)).re := by
    rw [show (-2 * k * p : ℂ) = ((-2 * k * p : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.re_ofReal_mul, refl, Complex.ofReal_neg]
  rw [solo, Complex.add_re, e]
  have := mul_nonneg (exp_pos (-2 * k * p)).le h2
  linarith

/-- Size of one half near `w`, from a lower bound at `q`. -/
theorem sized (h : Half k c κ A J E R N g) {t r N' : ℝ} (ht : t ∈ Icc 0 (J * R)) (hr : 0 < r)
    (hN : N ≤ N') (hN' : 0 < N') {w q : ℂ} (n : ℕ) (hw : -(c * t) + 32 * r ≤ w.re)
    (hw' : w.re + 32 * r ≤ A * R) (hq : -(c * t) + 32 * r ≤ q.re) (hq' : q.re + 32 * r ≤ A * R)
    (hlow : exp (-N') ≤ ‖g t q‖) (hd : ‖w - q‖ ≤ 3 * r * n) :
    Sized (g t) w r 0 (245 ^ n * N') := by
  have hsub {p : ℂ} (h1 : -(c * t) + 32 * r ≤ p.re) (h2 : p.re + 32 * r ≤ A * R) :
      ball p (32 * r) ⊆ {u : ℂ | -(c * t) ≤ u.re} ∩ {u : ℂ | u.re ≤ A * R} := fun z hz ↦ by
    have h3 := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
    rw [Complex.sub_re, abs_lt] at h3
    exact ⟨by simp only [mem_setOf_eq]; linarith, by simp only [mem_setOf_eq]; linarith⟩
  exact sized_chain ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _))
    (h.diff t).differentiableOn
    (fun z hz ↦ (h.up t ht z hz.1 hz.2).trans (exp_le_exp.mpr hN)) hr hN' n (hsub hq hq')
    (hsub hw hw') ⟨q, mem_closedBall_self hr.le, hlow⟩ hd

/-- Size of the whole solution on the side of the first half. -/
theorem sized_solo (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) {t r N' : ℝ} (ht : t ∈ Icc 0 (J * R)) (hr : 0 < r)
    (hN : N + 1 ≤ N') (hN' : 0 < N') {w q : ℂ} (n : ℕ) (hw : 32 * r ≤ w.re)
    (hw' : w.re + 32 * r ≤ A * R) (hq : 32 * r ≤ q.re) (hq' : q.re + 32 * r ≤ A * R)
    (hlow : exp (-N') ≤ ‖solo k g G t q‖) (hd : ‖w - q‖ ≤ 3 * r * n) :
    Sized (solo k g G t) w r 0 (245 ^ n * N') := by
  have hsub {p : ℂ} (h1 : 32 * r ≤ p.re) (h2 : p.re + 32 * r ≤ A * R) :
      ball p (32 * r) ⊆ {u : ℂ | 0 ≤ u.re} ∩ {u : ℂ | u.re ≤ A * R} := fun z hz ↦ by
    have h3 := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
    rw [Complex.sub_re, abs_lt] at h3
    exact ⟨by simp only [mem_setOf_eq]; linarith, by simp only [mem_setOf_eq]; linarith⟩
  exact sized_chain ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _))
    ((h.heat_solo h').joint.space t trivial |>.mono (subset_univ _))
    (fun z hz ↦ (h.norm_solo_le h' hc hκ ht hz.1 hz.2).trans (exp_le_exp.mpr hN)) hr hN' n
    (hsub hq hq') (hsub hw hw') ⟨q, mem_closedBall_self hr.le, hlow⟩ hd

/-- Size of both halves near a point in the common region, from lower bounds at two points. -/
theorem sized_both (h : Half k c κ A J E R N g) (h' : Half k c κ A J E R N G) {t r N' : ℝ}
    (ht : t ∈ Icc 0 (J * R)) (hr : 0 < r) (hN : N ≤ N') (hN' : 0 < N') {w q q' : ℂ} (n : ℕ)
    (hw : |w.re| ≤ c * t - 32 * r) (hw' : |w.re| + 32 * r ≤ A * R)
    (hq : -(c * t) + 32 * r ≤ q.re) (hq1 : q.re + 32 * r ≤ A * R)
    (hq' : -(c * t) + 32 * r ≤ q'.re) (hq1' : q'.re + 32 * r ≤ A * R)
    (hlow : exp (-N') ≤ ‖g t q‖) (hlow' : exp (-N') ≤ ‖G t q'‖) (hd : ‖w - q‖ ≤ 3 * r * n)
    (hd' : ‖-conj w - q'‖ ≤ 3 * r * n) :
    Sized (g t) w r 0 (245 ^ n * N') ∧ Sized (refl G t) w r 0 (245 ^ n * N') := by
  have h1 := abs_le.mp hw
  have h2 := le_abs_self w.re
  have h3 := neg_abs_le w.re
  refine ⟨h.sized ht hr hN hN' n (by linarith) (by linarith) hq hq1 hlow hd, ?_⟩
  have e : (-conj w).re = -w.re := by simp
  have h4 := h'.sized ht hr hN hN' (w := -conj w) n (by rw [e]; linarith) (by rw [e]; linarith)
    hq' hq1' hlow' hd'
  refine Sized.mirror (G := refl G t) ?_ ((h'.diff t).comp differentiable_neg) fun u ↦ ?_
  · simpa only [refl, neg_neg] using h4
  · simp only [refl]
    rw [← map_neg, h'.symm, RCLike.norm_conj]

end Half

end MMSE.Bounded
