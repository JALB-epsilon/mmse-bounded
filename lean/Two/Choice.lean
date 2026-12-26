import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-! Selection of a mode: two facts about differential inequalities at late times. -/

noncomputable section
open Set Real Filter Topology

namespace MMSE.Two

variable {s s' ε : ℝ → ℝ} {g T₀ : ℝ}

/-- A level that the function can only cross upwards is a lower barrier. -/
theorem barrier {c T₁ : ℝ} (hs : ∀ T, T₀ < T → HasDerivAt s (s' T) T) (hT₁ : T₀ < T₁)
    (h : ∀ T, T₁ ≤ T → s T = c → 0 < s' T) (h1 : c ≤ s T₁) : ∀ T, T₁ ≤ T → c ≤ s T := by
  intro T hT
  have h2 := image_le_of_deriv_right_lt_deriv_boundary (f := fun t ↦ -s t) (f' := fun t ↦ -s' t)
    (a := T₁) (b := T) (B := fun _ ↦ -c) (B' := fun _ ↦ 0)
    (fun t ht ↦ (hs t (hT₁.trans_le ht.1)).neg.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hs t (hT₁.trans_le ht.1)).neg.hasDerivWithinAt) (neg_le_neg h1)
    (fun t ↦ hasDerivAt_const t _)
    (fun t ht h3 ↦ neg_lt_zero.mpr (h t ht.1 (neg_injective h3))) ⟨hT, le_rfl⟩
  exact neg_le_neg_iff.mp h2

/-- **Zero or one.** A share that grows logistically up to a small error tends to zero or to
one. -/
theorem zero_or_one (hg : 0 < g) (hs : ∀ T, T₀ < T → HasDerivAt s (s' T) T)
    (h01 : ∀ T, T₀ < T → 0 ≤ s T ∧ s T ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ T, T₀ < T → g * (s T * (1 - s T)) - ε T ≤ s' T) :
    Tendsto s atTop (𝓝 0) ∨ Tendsto s atTop (𝓝 1) := by
  by_cases h0 : ∀ η > 0, ∀ᶠ T in atTop, s T < η
  · left
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    filter_upwards [h0 η hη, eventually_gt_atTop T₀] with T h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h01 T h2).1]
    exact h1
  right
  push_neg at h0
  obtain ⟨η, hη, hf⟩ := h0
  refine Metric.tendsto_nhds.mpr fun η' hη' ↦ ?_
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ δ < η' ∧ δ ≤ 1 / 4 :=
    ⟨min (min η (η' / 2)) (1 / 4), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith), min_le_right _ _⟩
  set m := g * (δ * (1 - δ)) / 2 with hm
  have hm0 : 0 < m := by
    have : 0 < 1 - δ := by linarith
    positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hε.eventually (gt_mem_nhds hm0)).and
    (eventually_gt_atTop T₀))
  have hlow (T : ℝ) (hT : T₁ ≤ T) (h1 : δ ≤ s T) (h2 : s T ≤ 1 - δ) : m ≤ s' T := by
    have h3 := h T (hT₁ T hT).2
    have h4 := (hT₁ T hT).1
    have h5 : δ * (1 - δ) ≤ s T * (1 - s T) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hg.le
    linarith
  obtain ⟨T₂, h2, hT₂⟩ := (hf.and_eventually (eventually_ge_atTop T₁)).exists
  have hT₂' : T₀ < T₂ := (hT₁ T₂ hT₂).2
  have b1 := barrier (c := δ) hs hT₂' (fun T hT h3 ↦ hm0.trans_le
    (hlow T (hT₂.trans hT) h3.ge (by linarith))) (hδ1.trans h2)
  obtain ⟨T₃, hT₃, h3⟩ : ∃ T, T₂ ≤ T ∧ 1 - δ ≤ s T := by
    by_contra! hcon
    set T := T₂ + 2 / m with hT
    have hTT : T₂ ≤ T := by have : 0 < 2 / m := by positivity
                            linarith
    have h4 := (convex_Icc T₂ T).mul_sub_le_image_sub_of_le_deriv (f := s) (C := m)
      (fun t ht ↦ (hs t (hT₂'.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hs t (hT₂'.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have h5 := (interior_subset ht).1
        rw [(hs t (hT₂'.trans_le h5)).deriv]
        exact hlow t (hT₂.trans h5) (b1 t h5) (hcon t h5).le)
      T₂ ⟨le_rfl, hTT⟩ T ⟨hTT, le_rfl⟩ hTT
    have h5 : m * (T - T₂) = 2 := by rw [hT]; field_simp; ring
    have h6 := (h01 T (hT₂'.trans_le hTT)).2
    have h7 := (h01 T₂ hT₂').1
    linarith
  have hT₃' : T₀ < T₃ := hT₂'.trans_le hT₃
  have b2 := barrier (c := 1 - δ) hs hT₃' (fun T hT h4 ↦ hm0.trans_le
    (hlow T (hT₂.trans (hT₃.trans hT)) (by linarith) h4.le)) h3
  filter_upwards [eventually_ge_atTop T₃] with T hT
  have h4 := b2 T hT
  have h5 := (h01 T (hT₃'.trans_le hT)).2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

variable {M M' : ℝ → ℂ} {Ω ω E : ℝ → ℝ} {B : ℝ}

/-- The squared size of a component and its derivative. -/
theorem hasDerivAt_sq {T : ℝ} (hM : HasDerivAt M (M' T) T) (c : ℝ) :
    ∃ r, HasDerivAt (fun t ↦ ‖M t‖ ^ 2) (2 * (c * ‖M T‖ ^ 2) + 2 * r) T ∧
      |r| ≤ ‖M T‖ * ‖M' T - c * M T‖ := by
  refine ⟨inner ℝ (M T) (M' T - c * M T), hM.norm_sq.congr_deriv ?_, abs_real_inner_le_norm _ _⟩
  have h1 : (c : ℂ) * M T = c • M T := (Complex.real_smul).symm
  have h2 : inner ℝ (M T) (c • M T) = c * ‖M T‖ ^ 2 := by
    rw [← h1, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [h1, inner_sub_right, h2]
  ring

/-- **Exact size.** A component whose relative growth rate is `ω` up to an integrable error has
the size `exp Ω`, where `Ω' = ω`. -/
theorem exact_size (hM : ∀ T, T₀ < T → HasDerivAt M (M' T) T)
    (hΩ : ∀ T, T₀ < T → HasDerivAt Ω (ω T) T) (hE : ∀ T, T₀ < T → HasDerivAt E (ε T) T)
    (hB : ∀ T, T₀ < T → |E T| ≤ B) (h : ∀ T, T₀ < T → ‖M' T - ω T * M T‖ ≤ ε T * ‖M T‖)
    {T₁ T : ℝ} (hT₁ : T₀ < T₁) (hT : T₁ ≤ T) :
    ‖M T₁‖ * exp (Ω T - Ω T₁ - 2 * B) ≤ ‖M T‖ ∧ ‖M T‖ ≤ ‖M T₁‖ * exp (Ω T - Ω T₁ + 2 * B) := by
  have key (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∀ t, T₀ < t → ∃ d, HasDerivAt
      (fun t ↦ ‖M t‖ ^ 2 * exp (-2 * Ω t - 2 * σ * E t)) d t ∧ σ * d ≤ 0 := fun t ht ↦ by
    obtain ⟨r, h1, h2⟩ := hasDerivAt_sq (hM t ht) (ω t)
    have h3 := (((hΩ t ht).const_mul (-2)).sub ((hE t ht).const_mul (2 * σ))).exp
    refine ⟨_, h1.mul h3, ?_⟩
    have h4 : |r| ≤ ε t * ‖M t‖ ^ 2 := by
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg (M t))
      linarith
    have h5 := abs_le.mp h4
    have h6 := exp_pos (-2 * Ω t - 2 * σ * E t)
    have h7 : σ * ((2 * (ω t * ‖M t‖ ^ 2) + 2 * r) * exp (-2 * Ω t - 2 * σ * E t) +
        ‖M t‖ ^ 2 * (exp (-2 * Ω t - 2 * σ * E t) * (-2 * ω t - 2 * σ * ε t))) =
        2 * exp (-2 * Ω t - 2 * σ * E t) * (σ * r - σ ^ 2 * (ε t * ‖M t‖ ^ 2)) := by ring
    refine le_of_eq_of_le h7 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  have hsub {t : ℝ} (ht : t ∈ Icc T₁ T) : T₀ < t := hT₁.trans_le ht.1
  have h1 : ‖M T‖ ^ 2 * exp (-2 * Ω T - 2 * 1 * E T) ≤
      ‖M T₁‖ ^ 2 * exp (-2 * Ω T₁ - 2 * 1 * E T₁) := by
    refine (antitoneOn_of_deriv_nonpos (convex_Icc T₁ T)
      (f := fun t ↦ ‖M t‖ ^ 2 * exp (-2 * Ω t - 2 * 1 * E t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    · obtain ⟨d, h2, -⟩ := key 1 (Or.inl rfl) t (hsub ht)
      exact h2.continuousAt.continuousWithinAt
    · obtain ⟨d, h2, -⟩ := key 1 (Or.inl rfl) t (hsub (interior_subset ht))
      exact h2.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h2, h3⟩ := key 1 (Or.inl rfl) t (hsub (interior_subset ht))
      rw [h2.deriv]; linarith
  have h2 : ‖M T₁‖ ^ 2 * exp (-2 * Ω T₁ - 2 * -1 * E T₁) ≤
      ‖M T‖ ^ 2 * exp (-2 * Ω T - 2 * -1 * E T) := by
    refine (monotoneOn_of_deriv_nonneg (convex_Icc T₁ T)
      (f := fun t ↦ ‖M t‖ ^ 2 * exp (-2 * Ω t - 2 * -1 * E t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    · obtain ⟨d, h2, -⟩ := key (-1) (Or.inr rfl) t (hsub ht)
      exact h2.continuousAt.continuousWithinAt
    · obtain ⟨d, h2, -⟩ := key (-1) (Or.inr rfl) t (hsub (interior_subset ht))
      exact h2.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h2, h3⟩ := key (-1) (Or.inr rfl) t (hsub (interior_subset ht))
      rw [h2.deriv]; linarith
  have b1 := abs_le.mp (hB T₁ hT₁)
  have b2 := abs_le.mp (hB T (hT₁.trans_le hT))
  have root {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h3 : x ^ 2 * exp (2 * u) ≤ y ^ 2 * exp (2 * v)) :
      x * exp u ≤ y * exp v := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
    exact_mod_cast h3
  constructor
  · have h3 := root (norm_nonneg (M T₁)) (norm_nonneg (M T)) (u := -Ω T₁ + E T₁) (v := -Ω T + E T)
      (by convert h2 using 3 <;> ring)
    calc _ = ‖M T₁‖ * exp (-Ω T₁ + E T₁) * exp (Ω T - E T₁ - 2 * B) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ ‖M T‖ * exp (-Ω T + E T) * exp (Ω T - E T₁ - 2 * B) := by gcongr
      _ = ‖M T‖ * exp (E T - E T₁ - 2 * B) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ ‖M T‖ * 1 := by
          gcongr
          rw [exp_le_one_iff]; linarith
      _ = _ := mul_one _
  · have h3 := root (norm_nonneg (M T)) (norm_nonneg (M T₁)) (u := -Ω T - E T) (v := -Ω T₁ - E T₁)
      (by convert h1 using 3 <;> ring)
    calc ‖M T‖ = ‖M T‖ * exp (-Ω T - E T) * exp (Ω T + E T) := by
          rw [mul_assoc, ← exp_add, show -Ω T - E T + (Ω T + E T) = 0 by ring, exp_zero, mul_one]
      _ ≤ ‖M T₁‖ * exp (-Ω T₁ - E T₁) * exp (Ω T + E T) := by gcongr
      _ = ‖M T₁‖ * exp (Ω T - Ω T₁ + (E T - E T₁)) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ _ := by gcongr; linarith

end MMSE.Two
