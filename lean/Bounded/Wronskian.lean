import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-! The velocity of a zero of a sum of two functions with opposite drifts.

`A = exp (k z) g₊` and `B = exp (-k z) g₋` solve `F_t = (F_zz - k ^ 2 F) / 2`.
A zero of `A + B` moves with minus one half of the logarithmic derivative of
the Wronskian, and also with a velocity controlled by the two logarithmic
derivatives of `g₊` and `g₋` alone. -/

noncomputable section
open Complex

namespace MMSE.Bounded

/-- Evolution of the Wronskian. The letters `aᵢ, bᵢ` are the spatial derivatives
of the two solutions at one point, and the time derivatives are replaced by the
heat equation with the term `k ^ 2`. -/
theorem wronskian_evolution {A₀ A₁ B₀ B₁ : ℝ → ℂ} {a₂ a₃ b₂ b₃ k : ℂ} {t : ℝ}
    (hA₀ : HasDerivAt A₀ ((a₂ - k ^ 2 * A₀ t) / 2) t)
    (hA₁ : HasDerivAt A₁ ((a₃ - k ^ 2 * A₁ t) / 2) t)
    (hB₀ : HasDerivAt B₀ ((b₂ - k ^ 2 * B₀ t) / 2) t)
    (hB₁ : HasDerivAt B₁ ((b₃ - k ^ 2 * B₁ t) / 2) t)
    (hA : A₀ t ≠ 0) (hD : A₁ t * B₀ t - A₀ t * B₁ t ≠ 0) :
    let D := A₁ t * B₀ t - A₀ t * B₁ t
    let Dz := a₂ * B₀ t - A₀ t * b₂
    let Dzz := a₃ * B₀ t + a₂ * B₁ t - A₁ t * b₂ - A₀ t * b₃
    HasDerivAt (fun s ↦ A₁ s * B₀ s - A₀ s * B₁ s)
      (D * (Dzz / D / 2 - A₁ t / A₀ t * (Dz / D) + a₂ / A₀ t - k ^ 2)) t := by
  intro D Dz Dzz
  have hD' : D ≠ 0 := hD
  convert (hA₁.mul hB₀).sub (hA₀.mul hB₁) using 1
  have e : D * (Dzz / D / 2 - A₁ t / A₀ t * (Dz / D) + a₂ / A₀ t - k ^ 2)
      = Dzz / 2 - A₁ t / A₀ t * Dz + a₂ / A₀ t * D - k ^ 2 * D := by
    field_simp
  rw [e]
  dsimp only [D, Dz, Dzz]
  field_simp
  ring

/-- At a zero of `A + B` the second derivative of the sum, divided by the first,
is the logarithmic derivative of the Wronskian. -/
theorem zero_ratio_wronskian {a₀ a₁ a₂ b₀ b₁ b₂ : ℂ} (h : a₀ + b₀ = 0) (ha : a₀ ≠ 0) :
    (a₂ + b₂) / (a₁ + b₁) = (a₂ * b₀ - a₀ * b₂) / (a₁ * b₀ - a₀ * b₁) := by
  have hb : b₀ = -a₀ := by linear_combination h
  subst hb
  rw [show a₂ * -a₀ - a₀ * b₂ = -a₀ * (a₂ + b₂) by ring,
    show a₁ * -a₀ - a₀ * b₁ = -a₀ * (a₁ + b₁) by ring,
    mul_div_mul_left _ _ (neg_ne_zero.mpr ha)]

/-- The sum of the two solutions on one time slice. -/
def twoSided (k : ℂ) (p m : ℂ → ℂ) (z : ℂ) : ℂ := exp (k * z) * p z + exp (-(k * z)) * m z

private theorem hasDerivAt_twoSided {k : ℂ} {p m p' m' : ℂ → ℂ} {z : ℂ}
    (hp : HasDerivAt p (p' z) z) (hm : HasDerivAt m (m' z) z) :
    HasDerivAt (twoSided k p m)
      (twoSided k (fun w ↦ k * p w + p' w) (fun w ↦ -(k * m w) + m' w) z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ k * w) k z := by
    simpa using (hasDerivAt_id z).const_mul k
  have h := (h1.cexp.mul hp).add (h1.neg.cexp.mul hm)
  convert h using 1
  simp only [twoSided, Pi.neg_apply]
  ring

/-- Formula for `f_zz / f_z` at a zero of `f` in terms of the logarithmic
derivatives of the two factors. -/
theorem zero_ratio {k : ℂ} {p m p₁ m₁ p₂ m₂ : ℂ → ℂ} {Z : ℂ}
    (hp : ∀ z, HasDerivAt p (p₁ z) z) (hp₁ : ∀ z, HasDerivAt p₁ (p₂ z) z)
    (hm : ∀ z, HasDerivAt m (m₁ z) z) (hm₁ : ∀ z, HasDerivAt m₁ (m₂ z) z)
    (h0 : twoSided k p m Z = 0) (hpZ : p Z ≠ 0) (hmZ : m Z ≠ 0)
    (hne : 2 * k + p₁ Z / p Z - m₁ Z / m Z ≠ 0) :
    deriv (deriv (twoSided k p m)) Z / deriv (twoSided k p m) Z =
      p₁ Z / p Z + m₁ Z / m Z +
        ((p₂ Z / p Z - (p₁ Z / p Z) ^ 2) - (m₂ Z / m Z - (m₁ Z / m Z) ^ 2)) /
          (2 * k + p₁ Z / p Z - m₁ Z / m Z) := by
  have d1 : deriv (twoSided k p m) =
      twoSided k (fun w ↦ k * p w + p₁ w) (fun w ↦ -(k * m w) + m₁ w) :=
    funext fun z ↦ (hasDerivAt_twoSided (hp z) (hm z)).deriv
  have d2 : deriv (deriv (twoSided k p m)) Z =
      twoSided k (fun w ↦ k * (k * p w + p₁ w) + (k * p₁ w + p₂ w))
        (fun w ↦ -(k * (-(k * m w) + m₁ w)) + (-(k * m₁ w) + m₂ w)) Z := by
    rw [d1]
    exact (hasDerivAt_twoSided (p' := fun w ↦ k * p₁ w + p₂ w)
      (m' := fun w ↦ -(k * m₁ w) + m₂ w)
      (((hp Z).const_mul k).add (hp₁ Z)) (((hm Z).const_mul k).neg.add (hm₁ Z))).deriv
  rw [d2, d1]
  simp only [twoSided] at h0 ⊢
  set P := p₁ Z / p Z with hP
  set M := m₁ Z / m Z with hM
  have eP : p₁ Z = P * p Z := by rw [hP, div_mul_cancel₀ _ hpZ]
  have eM : m₁ Z = M * m Z := by rw [hM, div_mul_cancel₀ _ hmZ]
  set P' := p₂ Z / p Z with hP'
  set M' := m₂ Z / m Z with hM'
  have eP' : p₂ Z = P' * p Z := by rw [hP', div_mul_cancel₀ _ hpZ]
  have eM' : m₂ Z = M' * m Z := by rw [hM', div_mul_cancel₀ _ hmZ]
  have hB : exp (-(k * Z)) * m Z = -(exp (k * Z) * p Z) := by linear_combination h0
  have ha : exp (k * Z) * p Z ≠ 0 := mul_ne_zero (exp_ne_zero _) hpZ
  have e1 : exp (k * Z) * (k * p Z + p₁ Z) + exp (-(k * Z)) * (-(k * m Z) + m₁ Z)
      = (exp (k * Z) * p Z) * (2 * k + P - M) := by
    rw [eP, eM]; linear_combination (-k + M) * hB
  have e2 : exp (k * Z) * (k * (k * p Z + p₁ Z) + (k * p₁ Z + p₂ Z)) +
        exp (-(k * Z)) * (-(k * (-(k * m Z) + m₁ Z)) + (-(k * m₁ Z) + m₂ Z))
      = (exp (k * Z) * p Z) * (2 * k * (P + M) + P' - M') := by
    rw [eP, eM, eP', eM']; linear_combination (k ^ 2 - 2 * k * M + M') * hB
  rw [e1, e2, mul_div_mul_left _ _ ha, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]
  ring

/-- Small logarithmic derivatives of the two factors give a small velocity,
with no loss from the size of the two exponentials. -/
theorem zero_ratio_bound {k₀ e e' : ℝ} {k P M P' M' : ℂ} (hk₀ : 0 < k₀) (hk : k₀ ≤ ‖k‖)
    (hP : ‖P‖ ≤ e) (hM : ‖M‖ ≤ e) (hP' : ‖P'‖ ≤ e') (hM' : ‖M'‖ ≤ e') (he : 2 * e ≤ k₀) :
    2 * k + P - M ≠ 0 ∧
      ‖P + M + (P' - M') / (2 * k + P - M)‖ ≤ 2 * e + 2 * e' / k₀ := by
  have h1 : k₀ ≤ ‖2 * k + P - M‖ := by
    have a : ‖2 * k‖ ≤ ‖2 * k + P - M‖ + ‖M - P‖ := by
      calc ‖2 * k‖ = ‖(2 * k + P - M) + (M - P)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have b : ‖M - P‖ ≤ e + e := (norm_sub_le _ _).trans (add_le_add hM hP)
    have c : ‖2 * k‖ = 2 * ‖k‖ := by rw [norm_mul]; norm_num
    linarith
  have he' : 0 ≤ e' := (norm_nonneg _).trans hP'
  refine ⟨fun h ↦ by rw [h, norm_zero] at h1; linarith, ?_⟩
  calc _ ≤ ‖P + M‖ + ‖(P' - M') / (2 * k + P - M)‖ := norm_add_le _ _
    _ ≤ (e + e) + (e' + e') / k₀ := by
        refine add_le_add ((norm_add_le _ _).trans (add_le_add hP hM)) ?_
        rw [norm_div]
        exact div_le_div₀ (by linarith)
          ((norm_sub_le _ _).trans (add_le_add hP' hM')) hk₀ h1
    _ = _ := by ring

end MMSE.Bounded
