import Bounded.Future
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Existence, uniqueness and derivative of the argument at which two weighted laws have the
same mass. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- Weighted moment with the exponent `T x ^ 2 / 2 + y x`. -/
def tmom (p : Measure ℝ) (j : ℕ) (w : ℝ × ℝ) : ℝ := mom p (fun _ ↦ w.2) j w.1

variable {p n : Measure ℝ} {K : ℝ}

theorem tmom_eq (p : Measure ℝ) (a : ℝ → ℝ) (j : ℕ) (T : ℝ) : tmom p j (T, a T) = mom p a j T :=
  rfl

variable [IsFiniteMeasure p] [IsFiniteMeasure n]

/-- The derivative of a weighted moment in both variables. -/
theorem hasFDerivAt_tmom (hK : ∀ᵐ x ∂p, |x| ≤ K) (j : ℕ) (w : ℝ × ℝ) :
    HasFDerivAt (tmom p j) ((tmom p (j + 2) w / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      tmom p (j + 1) w • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
  let e : ℝ × ℝ → ℝ → ℝ := fun w x ↦ w.1 * (x ^ 2 / 2) + w.2 * x
  let l : ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun x ↦
    (x ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl : Continuous l := by fun_prop
  have hint (i : ℕ) (w : ℝ × ℝ) : Integrable (fun x ↦ x ^ i * exp (e w x)) p :=
    integrable_weight hK (fun _ ↦ w.2) i w.1
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := p)
    (F := fun w x ↦ x ^ j * exp (e w x)) (F' := fun w x ↦ (x ^ j * exp (e w x)) • l x)
    (x₀ := w) (s := ball w 1) (bound := fun _ ↦ K ^ j *
      exp ((|w.1| + 1) * (K ^ 2 / 2) + (|w.2| + 1) * K) * (K ^ 2 / 2 + K))
    (ball_mem_nhds w one_pos)
    (Eventually.of_forall fun w ↦ (hint j w).aestronglyMeasurable) (hint j w)
    (by simp only [e]; fun_prop) ?_ (integrable_const _) ?_
  · refine h.congr_fderiv ?_
    have i2 := hint (j + 2) w
    have i1 := hint (j + 1) w
    have e1 : ∀ x, (x ^ j * exp (e w x)) • l x =
        (x ^ (j + 2) * exp (e w x) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (x ^ (j + 1) * exp (e w x)) • ContinuousLinearMap.snd ℝ ℝ ℝ := fun x ↦ by
      simp only [l, smul_add, smul_smul]
      congr 2 <;> ring
    simp only [e1]
    rw [integral_add ((i2.div_const 2).smul_const _) (i1.smul_const _), integral_smul_const,
      integral_smul_const, integral_div]
    rfl
  · filter_upwards [hK] with x hx v hv
    have hK0 : 0 ≤ K := (abs_nonneg x).trans hx
    have h2 : x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    have hv' := (mem_ball_iff_norm.mp hv).le
    have b1 : |v.1| ≤ |w.1| + 1 := by
      have h3 := norm_le_norm_add_norm_sub' v.1 w.1
      have h4 : ‖v.1 - w.1‖ ≤ ‖v - w‖ := norm_fst_le (v - w)
      simp only [Real.norm_eq_abs] at h3 h4
      linarith
    have b2 : |v.2| ≤ |w.2| + 1 := by
      have h3 := norm_le_norm_add_norm_sub' v.2 w.2
      have h4 : ‖v.2 - w.2‖ ≤ ‖v - w‖ := norm_snd_le (v - w)
      simp only [Real.norm_eq_abs] at h3 h4
      linarith
    have b3 : e v x ≤ (|w.1| + 1) * (K ^ 2 / 2) + (|w.2| + 1) * K := by
      refine (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)]
        gcongr
      · rw [abs_mul]; gcongr
    have b4 : ‖l x‖ ≤ K ^ 2 / 2 + K := by
      have f1 : ‖(x ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ K ^ 2 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            rw [one_mul]; exact norm_fst_le v
        calc _ ≤ x ^ 2 / 2 * 1 := by gcongr
          _ ≤ _ := by linarith
      have f2 : ‖x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ K := by
        rw [norm_smul, Real.norm_eq_abs]
        have : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            rw [one_mul]; exact norm_snd_le v
        calc _ ≤ |x| * 1 := by gcongr
          _ ≤ _ := by linarith
      exact (norm_add_le _ _).trans (add_le_add f1 f2)
    rw [norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
  · refine Eventually.of_forall fun x v _ ↦ ?_
    have h1 : HasFDerivAt (fun w ↦ e w x) (l x) v := by
      have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := v)).mul_const (x ^ 2 / 2)).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := v)).mul_const x)
      exact h2
    refine (h1.exp.const_mul (x ^ j)).congr_fderiv ?_
    rw [smul_smul]

theorem continuous_tmom (hK : ∀ᵐ x ∂p, |x| ≤ K) (j : ℕ) : Continuous (tmom p j) :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasFDerivAt_tmom hK j w).continuousAt

/-- Difference of the masses. -/
def excess (p n : Measure ℝ) (w : ℝ × ℝ) : ℝ := tmom p 0 w - tmom n 0 w

theorem hasStrictFDerivAt_excess (hp : ∀ᵐ x ∂p, |x| ≤ K) (hn : ∀ᵐ x ∂n, |x| ≤ K) (w : ℝ × ℝ) :
    HasStrictFDerivAt (excess p n)
      (((tmom p 2 w - tmom n 2 w) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (tmom p 1 w - tmom n 1 w) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f' := fun w ↦ ((tmom p 2 w - tmom n 2 w) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (tmom p 1 w - tmom n 1 w) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (Eventually.of_forall fun w ↦ ?_) ?_
  · refine ((hasFDerivAt_tmom hp 0 w).sub (hasFDerivAt_tmom hn 0 w)).congr_fderiv ?_
    ext
    · simp; ring
    · simp
  · have c1 := continuous_tmom hp 1
    have c2 := continuous_tmom hp 2
    have c3 := continuous_tmom hn 1
    have c4 := continuous_tmom hn 2
    fun_prop

/-- A function on which the excess vanishes, with a positive slope and no other zero, has the
expected derivative. -/
theorem hasDerivAt_of_excess (hp : ∀ᵐ x ∂p, |x| ≤ K) (hn : ∀ᵐ x ∂n, |x| ≤ K) {a : ℝ → ℝ}
    (ha : ∀ T y, excess p n (T, y) = 0 ↔ y = a T) {T : ℝ}
    (hs : 0 < tmom p 1 (T, a T) - tmom n 1 (T, a T)) :
    HasDerivAt a (-((tmom p 2 (T, a T) - tmom n 2 (T, a T)) / 2) /
      (tmom p 1 (T, a T) - tmom n 1 (T, a T))) T := by
  have h := hasStrictFDerivAt_excess hp hn (T, a T)
  generalize (tmom p 2 (T, a T) - tmom n 2 (T, a T)) / 2 = A at *
  generalize tmom p 1 (T, a T) - tmom n 1 (T, a T) = B at *
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse
    (F.prod (A • F + B • G)) (F.prod (B⁻¹ • (G - A • F)))
    (fun v ↦ by ext <;> simp [F, G]; field_simp)
    (fun v ↦ by ext <;> simp [F, G]; field_simp; ring)
  have hΦ : HasStrictFDerivAt (fun w : ℝ × ℝ ↦ (w.1, excess p n w))
      (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) (T, a T) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ)).prodMk h
  have h0 : (T, excess p n (T, a T)) = (T, (0 : ℝ)) := by rw [(ha T (a T)).mpr rfl]
  have h1 := hΦ.to_localInverse
  have h2 := hΦ.eventually_right_inverse
  dsimp only at h1 h2
  rw [h0] at h1 h2
  have hc : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) (1, 0) T :=
    (hasDerivAt_id T).prodMk (hasDerivAt_const T 0)
  have h4 := h1.hasFDerivAt.comp_hasDerivAt T hc
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt T h4
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change B⁻¹ * (0 - A * 1) = -A / B
    ring
  · filter_upwards [hc.continuousAt.eventually h2] with s hs
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp hs
    dsimp only at e1 e2
    set v := hΦ.localInverse _ _ _ (s, (0 : ℝ))
    have e3 : v = (s, v.2) := by rw [← e1]
    rw [e3] at e2
    exact ((ha s v.2).mp e2).symm

end MMSE.Bounded.Tilt
