import Bounded.Later
import Mathlib.MeasureTheory.Measure.Tilted

/-! The heat solution as a sum of two factors with opposite drifts. -/

noncomputable section
open MeasureTheory Real Set Filter

namespace MMSE.Bounded.Tilt

/-- The transform of a law for the exponent `T x ^ 2 / 2 + z x`. -/
def heat (ρ : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x) ∂ρ

theorem integral_tilted_mul (ρ : Measure ℝ) (f : ℝ → ℝ) (g : ℝ → ℂ) :
    ∫ x, g x ∂(ρ.tilted f) = ∫ x, ((exp (f x) / ∫ y, exp (f y) ∂ρ : ℝ) : ℂ) * g x ∂ρ :=
  (integral_tilted f g).trans
    (integral_congr_ae (Eventually.of_forall fun _ ↦ Complex.real_smul))

/-- One half of the law, in coordinates centered at the starting time `S`. -/
theorem heat_half (ρ : Measure ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (S a d k t : ℝ) (u : ℂ)
    (h0 : ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂ρ ≠ 0) :
    heat ρ (S + t) ((a - d * t : ℝ) + u) =
      (∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂ρ : ℝ) *
        Complex.exp (d * u + (t * (k ^ 2 - d ^ 2) / 2 : ℝ)) * (Complex.exp (σ * k * u) *
          factor (ρ.tilted fun x ↦ S * (x ^ 2 / 2) + a * x) σ k (d + σ * k) t u) := by
  set W := ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂ρ with hW
  have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast h0
  rw [heat, factor, integral_tilted_mul, const_mul_integral, const_mul_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← hW, Complex.ofReal_div (exp _) W, Complex.ofReal_exp]
  rw [show ∀ p q r s : ℂ, (W : ℂ) * p * (q * (r / W * s)) = p * q * r * s by
    intro p q r s; field_simp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  linear_combination ((t : ℂ) * k ^ 2 / 2) * hσ'

/-- Both halves with equal weight at the starting time. -/
theorem heat_split (p n : Measure ℝ) (S a d k t : ℝ) (u : ℂ)
    (h0 : ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂p ≠ 0)
    (heq : ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂n = ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂p) :
    heat p (S + t) ((a - d * t : ℝ) + u) + heat n (S + t) ((a - d * t : ℝ) + u) =
      (∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂p : ℝ) *
        Complex.exp (d * u + (t * (k ^ 2 - d ^ 2) / 2 : ℝ)) *
          (Complex.exp (k * u) *
              factor (p.tilted fun x ↦ S * (x ^ 2 / 2) + a * x) 1 k (d + k) t u +
            Complex.exp (-(k * u)) *
              factor (n.tilted fun x ↦ S * (x ^ 2 / 2) + a * x) (-1) k (d - k) t u) := by
  have h1 := heat_half p (σ := 1) (by norm_num) S a d k t u h0
  have h2 := heat_half n (σ := -1) (by norm_num) S a d k t u (heq ▸ h0)
  rw [heq] at h2
  rw [h1, h2, one_mul, neg_one_mul, ← sub_eq_add_neg]
  push_cast
  rw [one_mul, neg_one_mul, neg_mul]
  ring

end MMSE.Bounded.Tilt
