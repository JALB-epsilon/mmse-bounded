import Two.Finish
import Match.Assembly
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Conjugate zeros, and the proof of the statement on common indices. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

theorem heat_conj (ρ : Measure ℝ) (T : ℝ) (z : ℂ) : heat ρ T (conj z) = conj (heat ρ T z) := by
  have h := integral_conj (𝕜 := ℂ) (μ := ρ)
    (f := fun x : ℝ ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + z * x))
  rw [heat, heat]
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

theorem deriv_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hc : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have h1 := (hf z).hasDerivAt.star_conj
  have h2 : star ∘ f ∘ conj = f := by
    funext w
    change conj (f (conj w)) = f w
    rw [hc, Complex.conj_conj]
  rw [h2] at h1
  exact h1.deriv

variable {ρ P R : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] [IsProbabilityMeasure R]
  {K : ℝ} {a a' b b' : ℝ → ℝ}

theorem weight_conj (hρ : IsCompact ρ.support) (T : ℝ) (z : ℂ) :
    weight ρ T (conj z) = conj (weight ρ T z) := by
  have hd : Differentiable ℂ (heat ρ T) := fun w ↦ (Symm.heat_deriv hρ T w).differentiableAt
  rw [weight, weight, deriv_conj hd (heat_conj ρ T), map_mul, ← Complex.exp_conj, map_div₀, map_pow,
    map_mul, Complex.conj_ofReal, Complex.conj_ofNat]

/-- The primitive of the Gaussian at the opposite conjugate point. -/
theorem arc_conj : ∃ c : ℂ, ∀ w, Symm.arc w =
    -conj (Symm.arc (-conj w)) - c := by
  have hd (w : ℂ) : HasDerivAt (fun w ↦ -conj (Symm.arc (-conj w)) -
      Symm.arc w) 0 w := by
    have h1 : HasDerivAt (fun w ↦ Symm.arc (-w))
        (-Complex.exp (-((conj w) ^ 2) / 2)) (conj w) := by
      have := (Symm.arc_deriv (-conj w)).comp (conj w) (hasDerivAt_neg (conj w))
      refine this.congr_deriv ?_
      rw [neg_sq]; ring
    have h2 := h1.star_conj
    rw [Complex.conj_conj] at h2
    have h3 : HasDerivAt (fun w ↦ conj (Symm.arc (-conj w)))
        (-Complex.exp (-(w ^ 2) / 2)) w := by
      refine h2.congr_deriv ?_
      change conj (-Complex.exp (-((conj w) ^ 2) / 2)) = _
      rw [map_neg, ← Complex.exp_conj, map_div₀, map_neg, map_pow, Complex.conj_conj, Complex.conj_ofNat]
    refine (h3.neg.sub (Symm.arc_deriv w)).congr_deriv ?_
    ring
  refine ⟨-conj (Symm.arc (-conj 0)) - Symm.arc 0, fun w ↦ ?_⟩
  have h := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv) w 0
  beta_reduce at h
  linear_combination -h

/-- The critical value at the conjugate point, with a constant that does not depend on the law. -/
theorem peak_conj : ∃ c : ℂ, ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], IsCompact ρ.support →
    ∀ T : ℝ, 0 < T → ∀ z : ℂ, Symm.peak ρ T (conj z) = -conj (Symm.peak ρ T z) - c := by
  obtain ⟨c, hc⟩ := arc_conj
  refine ⟨c, fun ρ _ hρ T hT z ↦ ?_⟩
  have hi : Integrable (fun x : ℝ ↦ Symm.arc
      (Symm.turn T * x - z / Symm.turn T)) ρ :=
    SamplingLaw.CompactLaw.compact_int hρ
      (Symm.arc_differentiable.continuous.comp (by fun_prop))
  have ht : conj (Symm.turn T) = -Symm.turn T := by
    rw [Symm.turn_ofReal hT.le, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hj := integral_conj (𝕜 := ℂ) (μ := ρ)
    (f := fun x : ℝ ↦ Symm.arc (Symm.turn T * x - z / Symm.turn T))
  rw [Symm.peak, Symm.peak, Symm.crit, Symm.crit]
  refine Eq.trans ?_ (congrArg (fun x : ℂ ↦ -x - c) hj)
  beta_reduce
  have e (x : ℝ) : Symm.arc (Symm.turn T * x - conj z / Symm.turn T) =
      -conj (Symm.arc (Symm.turn T * x - z / Symm.turn T)) - c := by
    rw [hc]
    congr 4
    rw [map_sub, map_mul, map_div₀, ht, Complex.conj_conj, Complex.conj_ofReal, div_neg]
    ring
  simp only [e]
  have hi' : Integrable (fun x : ℝ ↦ -conj (Symm.arc
      (Symm.turn T * x - z / Symm.turn T))) ρ :=
    ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hi).neg)
  rw [integral_sub hi' (integrable_const c), integral_neg]
  simp
  rfl

theorem height_neg (j : ℤ) : height (-1 - j) = -height j := by
  rw [height, height]; push_cast; ring

theorem Follows.conj {z : ℝ → ℂ} {j : ℤ} {C T₁ : ℝ} (hρ : IsCompact ρ.support)
    (h : Follows ρ a z j C T₁) : Follows ρ a (fun T ↦ conj (z T)) (-1 - j) C T₁ := by
  refine ⟨fun T hT ↦ by rw [heat_conj, h.zero T hT, map_zero], fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · refine le_trans (le_of_eq ?_) (h.near T hT)
    rw [← Complex.norm_conj]
    congr 1
    rw [map_sub, map_add, map_mul, Complex.conj_conj, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, height_neg]
    push_cast; ring
  · obtain ⟨e, he, hw⟩ := h.weight T hT
    refine ⟨conj e, by rwa [Complex.norm_conj], ?_⟩
    rw [weight_conj hρ, hw, map_mul, map_add, Complex.conj_ofReal]
    congr 2
    rw [phase, phase, height_neg, map_mul, map_mul, Complex.conj_I, ← Complex.exp_conj, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, map_zpow₀, map_neg, map_one]
    have e1 : (-1 : ℂ) ^ (-1 - j) = -(-1) ^ j := by
      rw [zpow_sub₀ (by norm_num), zpow_neg_one]
      have : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by
        rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
      rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_left this]
      norm_num
    rw [e1]
    have e2 : (((-height j * slope (posHalf ρ) (negHalf ρ) a T / halfGap (posHalf ρ) (negHalf ρ) a T : ℝ)) : ℂ) *
        Complex.I - (((-height j) ^ 2 / (2 * T * halfGap (posHalf ρ) (negHalf ρ) a T ^ 2) : ℝ) : ℂ) =
        ((height j * slope (posHalf ρ) (negHalf ρ) a T / halfGap (posHalf ρ) (negHalf ρ) a T : ℝ) : ℂ) *
          -Complex.I - ((height j ^ 2 / (2 * T * halfGap (posHalf ρ) (negHalf ρ) a T ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2]
    ring

/-- Conjugate common zeros. -/
theorem common_conj {j : ℤ} {z y : ℝ → ℂ} {C T₁ : ℝ} (hP : IsCompact P.support)
    (hR : IsCompact R.support) (h : Symm.Common P R a b j j z y C T₁) :
    Symm.Common P R a b (-1 - j) (-1 - j) (fun T ↦ conj (z T)) (fun T ↦ conj (y T)) C (max T₁ 1) := by
  obtain ⟨c, hc⟩ := peak_conj
  have sub : Ici (max T₁ 1) ⊆ Ici T₁ := Ici_subset_Ici.mpr (le_max_left _ _)
  have late {μ : Measure ℝ} {α : ℝ → ℝ} {ζ : ℝ → ℂ} {i : ℤ} (g : Follows μ α ζ i C T₁) :
      Follows μ α ζ i C (max T₁ 1) :=
    ⟨fun T hT ↦ g.zero T ((le_max_left _ _).trans hT), fun T hT ↦ g.near T ((le_max_left _ _).trans hT),
      fun T hT ↦ g.weight T ((le_max_left _ _).trans hT)⟩
  refine ⟨late (Follows.conj hP h.left), late (Follows.conj hR h.right),
    Complex.continuous_conj.comp_continuousOn (h.cont_left.mono sub),
    Complex.continuous_conj.comp_continuousOn (h.cont_right.mono sub), fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · rw [weight_conj hP, weight_conj hR, h.weight T ((le_max_left _ _).trans hT)]
  · have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
    rw [hc P hP T hT0, hc R hR T hT0, h.peak T ((le_max_left _ _).trans hT)]

end MMSE.Two
