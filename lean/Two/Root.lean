import Two.Solve
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The square root of a function with a double zero, and the equation between two such roots. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two

/-- The square root near one. -/
def rt (N : ℂ) : ℂ := Complex.exp (Complex.log N / 2)

theorem rt_sq {N : ℂ} (h : N ≠ 0) : rt N ^ 2 = N := by
  rw [rt, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log h]

theorem ne_of_near {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 8) : N ≠ 0 := fun h0 ↦ by
  rw [h0, zero_sub, norm_neg, norm_one] at h
  norm_num at h

theorem rt_re {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 8) : 1 / 2 ≤ (rt N).re := by
  have h1 := Complex.norm_log_one_add_half_le_self (z := N - 1) (by linarith)
  rw [add_sub_cancel] at h1
  have h2 : ‖Complex.log N / 2‖ ≤ 3 / 32 := by
    rw [norm_div, Complex.norm_ofNat]; linarith
  have h3 := Complex.norm_exp_sub_one_le (x := Complex.log N / 2) (by linarith)
  have h4 := (abs_le.mp (Complex.abs_re_le_norm (rt N - 1))).1
  rw [Complex.sub_re, Complex.one_re] at h4
  rw [rt] at h4 ⊢
  linarith

theorem rt_close {N N' : ℂ} (h : ‖N - 1‖ ≤ 1 / 8) (h' : ‖N' - 1‖ ≤ 1 / 8) :
    ‖rt N - rt N'‖ ≤ ‖N - N'‖ := by
  have h1 : 1 ≤ ‖rt N + rt N'‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [Complex.add_re]
    linarith [rt_re h, rt_re h']
  have h2 : (rt N - rt N') * (rt N + rt N') = N - N' := by
    linear_combination rt_sq (ne_of_near h) - rt_sq (ne_of_near h')
  rw [← h2, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h1

theorem rt_one : rt 1 = 1 := by simp [rt]

/-- Twice the second integral divided by the square, from the second derivative. -/
def quot (J : ℂ → ℂ) (w : ℂ) : ℂ := 2 * ∫ θ in (0 : ℝ)..1, (1 - θ : ℂ) * J (θ * w)

/-- The root. -/
def root (J : ℂ → ℂ) (w : ℂ) : ℂ := w * rt (quot J w)

variable {J J' : ℂ → ℂ} {σ ε : ℝ} {w w' : ℂ}

theorem scale_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hw : w ∈ ball (0 : ℂ) σ) :
    (θ : ℂ) * w ∈ ball (0 : ℂ) σ := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1]
  exact (mul_le_of_le_one_left (norm_nonneg w) hθ.2).trans_lt hw

theorem quot_int (hJ : ContinuousOn J (ball 0 σ)) (hw : w ∈ ball (0 : ℂ) σ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - θ : ℂ) * J (θ * w)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact ContinuousOn.mul (by fun_prop) (hJ.comp (by fun_prop) fun θ hθ ↦ scale_mem hθ hw)

theorem quot_close (hJ : ContinuousOn J (ball 0 σ)) (hJ' : ContinuousOn J' (ball 0 σ))
    (hε : ∀ s ∈ ball (0 : ℂ) σ, ‖J s - J' s‖ ≤ ε) (hw : w ∈ ball (0 : ℂ) σ) :
    ‖quot J w - quot J' w‖ ≤ 2 * ε := by
  have e : quot J w - quot J' w = 2 * ∫ θ in (0 : ℝ)..1, (1 - θ : ℂ) * (J (θ * w) - J' (θ * w)) := by
    rw [quot, quot, ← mul_sub]
    congr 1
    refine (intervalIntegral.integral_sub (quot_int hJ hw) (quot_int hJ' hw)).symm.trans ?_
    exact intervalIntegral.integral_congr fun θ _ ↦ (mul_sub _ _ _).symm
  rw [e, norm_mul, Complex.norm_ofNat]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε)
    (f := fun θ : ℝ ↦ (1 - θ : ℂ) * (J (θ * w) - J' (θ * w))) fun θ hθ ↦ by
      rw [uIoc_of_le zero_le_one] at hθ
      have h2 := hε _ (scale_mem (Ioc_subset_Icc_self hθ) hw)
      have h3 : ‖(1 - θ : ℂ)‖ ≤ 1 := by
        have : (1 - θ : ℂ) = ((1 - θ : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [hθ.2])]
        linarith [hθ.1]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h2
  rw [sub_zero, abs_one, mul_one] at h1
  linarith

theorem quot_one (w : ℂ) : quot (fun _ ↦ 1) w = 1 := by
  have h1 : ∫ θ in (0 : ℝ)..1, (1 - θ : ℂ) * 1 = ((∫ θ in (0 : ℝ)..1, (1 - θ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    push_cast; ring
  have h2 : ∫ θ in (0 : ℝ)..1, (1 - θ) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    norm_num
  rw [quot, h1, h2]
  push_cast; ring

/-- A second derivative close to one. -/
structure Unit (J : ℂ → ℂ) (σ : ℝ) : Prop where
  hol : DifferentiableOn ℂ J (ball 0 σ)
  near : ∀ s ∈ ball (0 : ℂ) σ, ‖J s - 1‖ ≤ 1 / 16

theorem Unit.quot_near (h : Unit J σ) (hw : w ∈ ball (0 : ℂ) σ) : ‖quot J w - 1‖ ≤ 1 / 8 := by
  have := quot_close h.hol.continuousOn (J' := fun _ ↦ 1) continuousOn_const h.near hw
  rw [quot_one] at this
  linarith

theorem Unit.root_near (h : Unit J σ) (hw : w ∈ ball (0 : ℂ) σ) :
    ‖root J w - w‖ ≤ ‖w‖ * (1 / 8) := by
  have e : root J w - w = w * (rt (quot J w) - rt 1) := by rw [root, rt_one]; ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
  exact (rt_close (h.quot_near hw) (by simp)).trans (h.quot_near hw)

theorem Unit.root_le (h : Unit J σ) (hw : w ∈ ball (0 : ℂ) σ) : ‖root J w‖ ≤ 2 * ‖w‖ := by
  have h1 := h.root_near hw
  have h2 := norm_le_norm_add_norm_sub' (root J w) w
  linarith [norm_nonneg w]

theorem Unit.root_close (h : Unit J σ) (h' : Unit J' σ)
    (hε : ∀ s ∈ ball (0 : ℂ) σ, ‖J s - J' s‖ ≤ ε) (hw : w ∈ ball (0 : ℂ) σ) :
    ‖root J w - root J' w‖ ≤ ‖w‖ * (2 * ε) := by
  rw [root, root, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left ((rt_close (h.quot_near hw) (h'.quot_near hw)).trans
    (quot_close h.hol.continuousOn h'.hol.continuousOn hε hw)) (norm_nonneg w)

/-- The square of the root is twice the function. -/
theorem Unit.root_sq (h : Unit J σ) {H H' : ℂ → ℂ} (h1 : ∀ s ∈ ball (0 : ℂ) σ, HasDerivAt H (H' s) s)
    (h2 : ∀ s ∈ ball (0 : ℂ) σ, HasDerivAt H' (J s) s) (h3 : H 0 = 0) (h4 : H' 0 = 0)
    (hw : w ∈ ball (0 : ℂ) σ) : root J w ^ 2 = 2 * H w := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun θ : ℝ ↦ (1 - θ : ℂ) * (w * H' (θ * w)) + H (θ * w))
      (w ^ 2 * ((1 - θ : ℂ) * J (θ * w))) θ := fun θ hθ ↦ by
    rw [uIcc_of_le zero_le_one] at hθ
    have hm := scale_mem hθ hw
    have d0 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * w) w θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const w
    have d1 := HasDerivAt.comp_of_eq θ (h1 _ hm) d0 rfl
    have d2 := HasDerivAt.comp_of_eq θ (h2 _ hm) d0 rfl
    have d3 : HasDerivAt (fun θ : ℝ ↦ (1 - θ : ℂ)) (-1) θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.const_sub (1 : ℂ)
    refine ((d3.mul (d2.const_mul w)).add d1).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((quot_int h.hol.continuousOn hw).const_mul (w ^ 2))
  have h6 : ∫ θ in (0 : ℝ)..1, w ^ 2 * ((1 - θ : ℂ) * J (θ * w)) =
      w ^ 2 * ∫ θ in (0 : ℝ)..1, (1 - θ : ℂ) * J (θ * w) :=
    intervalIntegral.integral_const_mul _ _
  rw [h6] at h5
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul, sub_self, h3, h4, mul_zero,
    zero_add, sub_zero, add_zero] at h5
  rw [root, mul_pow, rt_sq (ne_of_near (h.quot_near hw)), quot]
  linear_combination 2 * h5

/-- Roots along a holomorphic family are holomorphic. -/
theorem root_family {J : ℂ → ℂ → ℂ} {c : ℂ} {r : ℝ} {W : ℂ → ℂ}
    (hJ : DifferentiableOn ℂ (Function.uncurry J) (ball c r ×ˢ ball 0 σ))
    (hn : ∀ t ∈ ball c r, Unit (J t) σ) (hW : DifferentiableOn ℂ W (ball c r))
    (hm : MapsTo W (ball c r) (ball 0 σ)) :
    DifferentiableOn ℂ (fun t ↦ root (J t) (W t)) (ball c r) := by
  have h1 : DifferentiableOn ℂ (fun t ↦ ∫ θ in (0 : ℝ)..1, (1 - θ : ℂ) * J t (θ * W t))
      (ball c r) := by
    refine holo_int (g := fun t θ ↦ (1 - θ : ℂ) * J t (θ * W t)) (fun θ hθ ↦ ?_) ?_
    · refine (hJ.comp (f := fun t ↦ (t, (θ : ℂ) * W t)) (differentiableOn_id.prodMk
        (hW.const_mul _)) fun t ht ↦ ⟨ht, scale_mem hθ (hm ht)⟩).const_mul _
    · refine ContinuousOn.mul (by fun_prop) (hJ.continuousOn.comp
        (f := fun q : ℂ × ℝ ↦ (q.1, (q.2 : ℂ) * W q.1)) (continuousOn_fst.prodMk
          (ContinuousOn.mul (by fun_prop) (hW.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1)))
          fun q hq ↦ ⟨hq.1, scale_mem hq.2 (hm hq.1)⟩)
  intro t ht
  have h2 := (hn t ht).quot_near (hm ht)
  have h3 : quot (J t) (W t) ∈ Complex.slitPlane := by
    have := Complex.mem_slitPlane_of_norm_lt_one (z := quot (J t) (W t) - 1) (by linarith)
    rwa [add_sub_cancel] at this
  exact (hW t ht).mul ((((h1 t ht).const_mul 2).clog h3).div_const 2).cexp

theorem Unit.hol_root (h : Unit J σ) : DifferentiableOn ℂ (root J) (ball 0 σ) := by
  refine root_family (J := fun _ ↦ J) (W := fun w ↦ w) ?_ (fun _ _ ↦ h) differentiableOn_id
    fun _ h ↦ h
  exact h.hol.comp differentiableOn_snd fun q hq ↦ hq.2

/-- The root is close to the identity in the Lipschitz sense. -/
theorem Unit.root_lip (h : Unit J σ) (hσ : 0 < σ) (hw : w ∈ closedBall (0 : ℂ) (σ / 2))
    (hw' : w' ∈ closedBall (0 : ℂ) (σ / 2)) :
    ‖(root J w - w) - (root J w' - w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
  have hd : DifferentiableOn ℂ (fun w ↦ root J w - w) (ball 0 σ) := h.hol_root.sub differentiableOn_id
  refine (convex_closedBall (0 : ℂ) (σ / 2)).norm_image_sub_le_of_norm_deriv_le
    (f := fun w ↦ root J w - w) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hw' hw
  · exact hd.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hx))
  · have h1 : closedBall x (σ / 4) ⊆ ball 0 σ := by
      refine (closedBall_subset_closedBall' (ε₂ := 3 * σ / 4) ?_).trans
        (closedBall_subset_ball (by linarith))
      have := mem_closedBall.mp hx
      linarith
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (R := σ / 4)
      (C := 3 * σ / 4 * (1 / 8)) (f := fun w ↦ root J w - w) (by positivity)
      ((hd.mono h1).diffContOnCl_ball le_rfl) fun s hs ↦ by
        refine (h.root_near (h1 (sphere_subset_closedBall hs))).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have h3 := norm_le_norm_add_norm_sub' s x
        rw [mem_sphere_iff_norm.mp hs] at h3
        have := mem_closedBall_zero_iff.mp hx
        linarith
    refine h2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem root_conj (h : Unit J σ) (hJ : ∀ s, conj (J s) = J (conj s)) (hw : w ∈ ball (0 : ℂ) σ) :
    root J (conj w) = conj (root J w) := by
  have h1 : quot J (conj w) = conj (quot J w) := by
    rw [quot, quot, map_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine congrArg₂ (· * ·) (Complex.conj_ofNat 2).symm (Eq.trans ?_ (integral_conj (𝕜 := ℂ)
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := fun θ : ℝ ↦ (1 - θ : ℂ) * J (θ * w))))
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, hJ]
  have h2 := h.quot_near hw
  have h3 : quot J w ∈ Complex.slitPlane := by
    have := Complex.mem_slitPlane_of_norm_lt_one (z := quot J w - 1) (by linarith)
    rwa [add_sub_cancel] at this
  rw [root, root, map_mul, h1, rt, rt, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi h3),
    ← Complex.exp_conj, map_div₀, Complex.conj_ofNat]

/-- **The zero of a difference of two functions with double zeros.** The two functions are given
by their second derivatives `J₁ t`, `J₂ t`, and `r t` is the distance of the double zeros. The
solution is close to a real number that does not depend on `t`. -/
theorem exists_zero {J₁ J₂ : ℂ → ℂ → ℂ} {I₁ I₂ : ℂ → ℂ} {r : ℂ → ℂ} {τ η : ℝ} {x₀ : ℝ} (hσ : 0 < σ)
    (h1 : DifferentiableOn ℂ (Function.uncurry J₁) (ball 0 τ ×ˢ ball 0 σ))
    (h2 : DifferentiableOn ℂ (Function.uncurry J₂) (ball 0 τ ×ˢ ball 0 σ))
    (n1 : ∀ t ∈ ball (0 : ℂ) τ, Unit (J₁ t) σ) (n2 : ∀ t ∈ ball (0 : ℂ) τ, Unit (J₂ t) σ)
    (m1 : Unit I₁ σ) (m2 : Unit I₂ σ) (c1 : ∀ s, conj (I₁ s) = I₁ (conj s))
    (c2 : ∀ s, conj (I₂ s) = I₂ (conj s))
    (d1 : ∀ t ∈ ball (0 : ℂ) τ, ∀ s ∈ ball (0 : ℂ) σ, ‖J₁ t s - I₁ s‖ ≤ ε)
    (d2 : ∀ t ∈ ball (0 : ℂ) τ, ∀ s ∈ ball (0 : ℂ) σ, ‖J₂ t s - I₂ s‖ ≤ ε) (hε : 0 ≤ ε)
    (hr : DifferentiableOn ℂ r (ball 0 τ)) (r1 : ∀ t ∈ ball (0 : ℂ) τ, ‖r t‖ ≤ σ / 8)
    (r2 : ∀ t ∈ ball (0 : ℂ) τ, ‖r t - x₀‖ ≤ η) (hx₀ : |x₀| ≤ σ / 8) :
    ∃ (W : ℂ → ℂ) (x : ℝ), DifferentiableOn ℂ W (ball 0 τ) ∧ ∀ t ∈ ball (0 : ℂ) τ,
      ‖W t‖ ≤ 2 * ‖r t‖ ∧ root (J₁ t) (W t) = -root (J₂ t) (W t + r t) ∧
        ‖W t - x‖ ≤ 10 * (|x₀| * ε) + 2 * η := by
  have shift {w q : ℂ} (hw : w ∈ closedBall (0 : ℂ) (σ / 4)) (hq : ‖q‖ ≤ σ / 8) :
      w + q ∈ closedBall (0 : ℂ) (σ / 2) := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    linarith [norm_add_le w q]
  have half {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (σ / 2)) : w ∈ ball (0 : ℂ) σ :=
    closedBall_subset_ball (by linarith) hw
  have quarter {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (σ / 4)) : w ∈ closedBall (0 : ℂ) (σ / 2) :=
    closedBall_subset_closedBall (by linarith) hw
  have lip {A B : ℂ → ℂ} (hA : Unit A σ) (hB : Unit B σ) {q : ℂ} (hq : ‖q‖ ≤ σ / 8) :
      ∀ w ∈ closedBall (0 : ℂ) (σ / 4), ∀ w' ∈ closedBall (0 : ℂ) (σ / 4),
        ‖(root A w + root B (w + q) - 2 * w) - (root A w' + root B (w' + q) - 2 * w')‖ ≤
          ‖w - w'‖ := by
    intro w hw w' hw'
    have e : (root A w + root B (w + q) - 2 * w) - (root A w' + root B (w' + q) - 2 * w') =
        ((root A w - w) - (root A w' - w')) +
          ((root B (w + q) - (w + q)) - (root B (w' + q) - (w' + q))) := by ring
    have a1 := hA.root_lip hσ (quarter hw) (quarter hw')
    have a2 := hB.root_lip hσ (shift hw hq) (shift hw' hq)
    rw [add_sub_add_right_eq_sub] at a2
    rw [e]
    linarith [norm_add_le ((root A w - w) - (root A w' - w'))
      ((root B (w + q) - (w + q)) - (root B (w' + q) - (w' + q)))]
  have hzero {A B : ℂ → ℂ} (hB : Unit B σ) {q : ℂ} (hq : ‖q‖ ≤ σ / 8) :
      ‖root A 0 + root B (0 + q)‖ ≤ 2 * ‖q‖ := by
    have : root A 0 = 0 := by simp [root]
    rw [this, zero_add, zero_add]
    exact hB.root_le (mem_ball_zero_iff.mpr (by linarith))
  have hx₀' : ‖(x₀ : ℂ)‖ ≤ σ / 8 := by rwa [Complex.norm_real]
  obtain ⟨W, hW, hW'⟩ := exists_solution (Φ := fun t w ↦ root (J₁ t) w + root (J₂ t) (w + r t))
    (c := 0) (r := τ) (ρ := σ / 4) (by positivity)
    (fun W hW hm ↦ (root_family h1 n1 hW fun t ht ↦ half (quarter (hm ht))).add
      (root_family h2 n2 (hW.add hr) fun t ht ↦ half (shift (hm ht) (r1 t ht))))
    (fun t ht ↦ lip (n1 t ht) (n2 t ht) (r1 t ht))
    fun t ht ↦ (hzero (n2 t ht) (r1 t ht)).trans (by linarith [r1 t ht])
  -- the frozen equation
  obtain ⟨X, -, hX⟩ := exists_solution (Φ := fun _ w ↦ root I₁ w + root I₂ (w + x₀))
    (c := 0) (r := 1) (ρ := σ / 4) (by positivity)
    (fun W hW hm ↦ (root_family (J := fun _ ↦ I₁) (m1.hol.comp differentiableOn_snd fun q hq ↦ hq.2)
      (fun _ _ ↦ m1) hW fun t ht ↦ half (quarter (hm ht))).add
      (root_family (J := fun _ ↦ I₂) (m2.hol.comp differentiableOn_snd fun q hq ↦ hq.2)
        (fun _ _ ↦ m2) (hW.add (differentiableOn_const _)) fun t ht ↦ half (shift (hm ht) hx₀')))
    (fun t _ ↦ lip m1 m2 hx₀')
    fun t _ ↦ (hzero m2 hx₀').trans (by linarith)
  obtain ⟨hX1, hX2⟩ := hX 0 (mem_ball_self one_pos)
  set y := X 0 with hy
  have hy1 : ‖y‖ ≤ 2 * |x₀| := by
    have := hX1.trans (hzero (A := I₁) m2 hx₀')
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hym : y ∈ closedBall (0 : ℂ) (σ / 4) := mem_closedBall_zero_iff.mpr (by linarith)
  have hycm : conj y ∈ closedBall (0 : ℂ) (σ / 4) := by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact mem_closedBall_zero_iff.mp hym
  have hreal : conj y = y := by
    have e1 : root I₁ (conj y) + root I₂ (conj y + x₀) = 0 := by
      have e2 : conj y + (x₀ : ℂ) = conj (y + x₀) := by rw [map_add, Complex.conj_ofReal]
      rw [e2, root_conj m1 c1 (half (quarter hym)), root_conj m2 c2 (half (shift hym hx₀')),
        ← map_add, hX2, map_zero]
    have e3 := residual (Φ := fun _ w ↦ root I₁ w + root I₂ (w + x₀)) (t := 0) (lip m1 m2 hx₀')
      hycm hym
    beta_reduce at e3 hX2
    rw [e1, hX2, sub_zero, norm_zero] at e3
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e3 (norm_nonneg _)))
  have hyre : (y.re : ℂ) = y := Complex.conj_eq_iff_re.mp hreal
  refine ⟨W, y.re, hW, fun t ht ↦ ?_⟩
  obtain ⟨w1, w2⟩ := hW' t ht
  have w3 : ‖W t‖ ≤ 2 * ‖r t‖ := w1.trans (hzero (n2 t ht) (r1 t ht))
  have hWm : W t ∈ closedBall (0 : ℂ) (σ / 4) :=
    mem_closedBall_zero_iff.mpr (by linarith [r1 t ht])
  refine ⟨w3, eq_neg_of_add_eq_zero_left w2, ?_⟩
  rw [hyre, norm_sub_rev]
  have e3 := residual (Φ := fun t w ↦ root (J₁ t) w + root (J₂ t) (w + r t)) (t := t)
    (lip (n1 t ht) (n2 t ht) (r1 t ht)) hym hWm
  beta_reduce at e3 w2
  rw [w2, sub_zero] at e3
  refine e3.trans ?_
  have e4 : root (J₁ t) y + root (J₂ t) (y + r t) = (root (J₁ t) y - root I₁ y) +
      (root (J₂ t) (y + x₀) - root I₂ (y + x₀)) + (root (J₂ t) (y + r t) - root (J₂ t) (y + x₀)) := by
    linear_combination hX2
  have b1 := (n1 t ht).root_close m1 (d1 t ht) (half (quarter hym))
  have b2 := (n2 t ht).root_close m2 (d2 t ht) (half (shift hym hx₀'))
  have b3 := (n2 t ht).root_lip hσ (shift hym (r1 t ht)) (shift hym hx₀')
  have b4 : ‖root (J₂ t) (y + r t) - root (J₂ t) (y + x₀)‖ ≤ 3 / 2 * η := by
    have e5 : root (J₂ t) (y + r t) - root (J₂ t) (y + x₀) =
        ((root (J₂ t) (y + r t) - (y + r t)) - (root (J₂ t) (y + x₀) - (y + x₀))) + (r t - x₀) := by
      ring
    have e6 : (y + r t) - (y + (x₀ : ℂ)) = r t - x₀ := by ring
    rw [e6] at b3
    rw [e5]
    linarith [norm_add_le ((root (J₂ t) (y + r t) - (y + r t)) - (root (J₂ t) (y + x₀) - (y + x₀)))
      (r t - x₀), r2 t ht]
  have b5 : ‖y + (x₀ : ℂ)‖ ≤ 3 * |x₀| := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have b6 : ‖y‖ * (2 * ε) ≤ 2 * |x₀| * (2 * ε) := by gcongr
  have b7 : ‖y + (x₀ : ℂ)‖ * (2 * ε) ≤ 3 * |x₀| * (2 * ε) := by gcongr
  have b8 : 0 ≤ η := (norm_nonneg _).trans (r2 t ht)
  rw [e4]
  refine (norm_add₃_le).trans ?_
  linarith

end MMSE.Two
