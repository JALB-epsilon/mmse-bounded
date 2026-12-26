import Two.Curv
import Two.CloseBoth
import Match.Family

/-! An exact zero of the transform of the difference near each common zero. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

theorem germ_at {w : ℝ → ℂ} {W : ℝ → ℂ → ℂ} {S : ℝ}
    (hW : ∀ T, S < T → DifferentiableOn ℂ (W T) (ball 0 1))
    (he : ∀ T, S < T → ∀ t : ℝ, |t| < 1 → W T t = w (T + t)) (T : ℝ) (hT : S < T) (t : ℝ)
    (ht : |t| < 1) : HasDerivAt w (deriv (W T) t) (T + t) := by
  have hm : (t : ℂ) ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, Complex.norm_real]
  have h1 := (((hW T hT).differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt).comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ ↦ w (T + s)) (deriv (W T) t) t := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
    exact (he T hT s hs).symm
  have h3 : HasDerivAt (fun s : ℝ ↦ w (T + s)) (deriv (W T) t) (T + t - T) := by
    rwa [add_sub_cancel_left]
  simpa using h3.comp_sub_const (T + t) T

/-- A function of real time that extends holomorphically near every time is continuously
differentiable. -/
theorem germ {w : ℝ → ℂ} {W : ℝ → ℂ → ℂ} {S : ℝ}
    (hW : ∀ T, S < T → DifferentiableOn ℂ (W T) (ball 0 1))
    (he : ∀ T, S < T → ∀ t : ℝ, |t| < 1 → W T t = w (T + t)) :
    (∀ T, S < T → HasDerivAt w (deriv (W T) 0) T) ∧
      ContinuousOn (fun T ↦ deriv (W T) 0) (Ioi S) := by
  have key := germ_at hW he
  have first (T : ℝ) (hT : S < T) : HasDerivAt w (deriv (W T) 0) T := by
    simpa using key T hT 0 (by simp)
  refine ⟨first, fun T hT ↦ ContinuousAt.continuousWithinAt ?_⟩
  have h4 : ContinuousAt (fun s : ℝ ↦ deriv (W T) ((s - T : ℝ) : ℂ)) T := by
    have h5 : ContinuousAt (deriv (W T)) (((T - T : ℝ)) : ℂ) := by
      rw [sub_self, Complex.ofReal_zero]
      exact (((hW T hT).deriv isOpen_ball).continuousOn).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    exact ContinuousAt.comp (f := fun s : ℝ ↦ ((s - T : ℝ) : ℂ)) h5 (by fun_prop)
  refine h4.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hT, ball_mem_nhds T one_pos] with s hs hs1
  rw [mem_ball, Real.dist_eq] at hs1
  have h6 := key T hT (s - T) hs1
  rw [add_sub_cancel] at h6
  exact h6.unique (first s hs)

theorem deriv_small {W : ℂ → ℂ} {x : ℂ} {B : ℝ} (hW : DifferentiableOn ℂ W (ball 0 1))
    (hB : ∀ t ∈ ball (0 : ℂ) 1, ‖W t - x‖ ≤ B) : ‖deriv W 0‖ ≤ 2 * B := by
  have hs : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2) (C := B)
    (f := fun t ↦ W t - x) (by norm_num)
    (((hW.sub_const x).mono hs).diffContOnCl_ball le_rfl)
    fun t ht ↦ hB t (hs (sphere_subset_closedBall ht))
  rw [deriv_sub_const] at h1
  linarith

/-- The small solution is unique. -/
theorem zero_unique {A B : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ) (hA : Unit A σ) (hB : Unit B σ) {q w w' : ℂ}
    (hq : ‖q‖ ≤ σ / 8) (hw : ‖w‖ ≤ σ / 4) (hw' : ‖w'‖ ≤ σ / 4)
    (h : root A w = -root B (w + q)) (h' : root A w' = -root B (w' + q)) : w = w' := by
  have a1 := hA.root_lip hσ (w := w) (w' := w') (mem_closedBall_zero_iff.mpr (by linarith))
    (mem_closedBall_zero_iff.mpr (by linarith))
  have a2 := hB.root_lip hσ (w := w + q) (w' := w' + q)
    (mem_closedBall_zero_iff.mpr (by linarith [norm_add_le w q]))
    (mem_closedBall_zero_iff.mpr (by linarith [norm_add_le w' q]))
  rw [add_sub_add_right_eq_sub] at a2
  have e : 2 * (w - w') = -(((root A w - w) - (root A w' - w')) +
      ((root B (w + q) - (w + q)) - (root B (w' + q) - (w' + q)))) := by
    linear_combination h - h'
  have h3 : ‖2 * (w - w')‖ ≤ ‖w - w'‖ := by
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    linarith
  rw [norm_mul, Complex.norm_ofNat] at h3
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}
  {a a' b b' : ℝ → ℝ} {z y : ℝ → ℂ} {j : ℤ} {C₀ T₀ : ℝ}

/-- The size of the errors for the zero of the difference. -/
def both₂ (P R : Measure ℝ) (a b u : ℝ → ℝ) (T : ℝ) : ℝ := total P R a b T + u T

/-- The correction `w` is at most twice the distance of the two zeros and is holomorphic in time. -/
def Tied (z y w : ℝ → ℂ) (T₁ : ℝ) : Prop := ∀ T, T₁ < T → ‖w T‖ ≤ 2 * ‖z T - y T‖ ∧
  ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, ‖W t‖ ≤ 1) ∧
    ∀ t : ℝ, |t| < 1 → W t = w (T + t)

set_option maxHeartbeats 1000000 in
/-- **A zero of the difference.** Near a common zero `z` of `P` the transform of the difference of
the tails has a zero `z + w`, with `w'` and the imaginary part of `w` of integrable size. -/
theorem exists_diff_zero (hP : Ends P K) (hR : Ends R K)
    (h : Balance (posHalf P) (negHalf P) K 0 a a') (h' : Balance (posHalf R) (negHalf R) K 0 b b')
    (hc : Symm.Common P R a b j j z y C₀ T₀) {C' T₂ T₃ : ℝ} {u : ℝ → ℝ} (hC' : 0 ≤ C')
    (hk : ∀ T, T₂ ≤ T → |halfGap (posHalf P) (negHalf P) a T -
      halfGap (posHalf R) (negHalf R) b T| ≤ C' * total P R a b T)
    (hδ : ∀ T, T₂ ≤ T → |Balance.slope (posHalf P) (negHalf P) a T -
      Balance.slope (posHalf R) (negHalf R) b T| ≤ C' * total P R a b T)
    (hu : ∀ T, T₃ < T → 0 ≤ u T ∧ |a T - b T| ≤ T * u T)
    (hu0 : Tendsto (fun T ↦ T * u T) atTop (𝓝 0)) :
    ∃ (w w' : ℝ → ℂ) (C T₁ : ℝ), 0 ≤ C ∧ 2 ≤ T₁ ∧ T₀ ≤ T₁ ∧ ContinuousOn w' (Ioi T₁) ∧
      Tied z y w T₁ ∧ ∀ T, T₁ < T → tr volume (tails P R) T (z T + w T) = 0 ∧ HasDerivAt w (w' T) T ∧
        ‖w T‖ ≤ C * (T * u T + total P R a b T) ∧ |(w T).im| ≤ C * both₂ P R a b u T ∧
        ‖w' T‖ ≤ C * both₂ P R a b u T := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have := hR.halves.neZero_right
  have := hR.halves.neZero_left
  have hK := h.pos
  obtain ⟨C₁, S₁, hC₁, n1, m1, l1⟩ := local_curv hP h hc.left
  obtain ⟨C₂, S₂, hC₂, n2, m2, l2⟩ := local_curv hR h' hc.right
  set σ := radius K with hσd
  have hσ : 0 < σ := radius_pos hK
  set q := |height j| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  set v := total P R a b with hv
  have hv0 (T : ℝ) : 0 ≤ v T := add_nonneg (h.spread_nonneg T) (h'.spread_nonneg T)
  have hvt : Tendsto v atTop (𝓝 0) := by simpa using h.tendsto_spread.add h'.tendsto_spread
  set H := C' + 1 + 4 * q * C' / K ^ 2 + C₁ + C₂ with hH
  have hH0 : 0 ≤ H := by positivity
  have hsm : Tendsto (fun T ↦ (H + 1) * (T * u T + v T)) atTop (𝓝 0) := by
    simpa using (hu0.add hvt).const_mul (H + 1)
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp (hsm.eventually (gt_mem_nhds
    (show (0 : ℝ) < min (σ / 8) 1 by positivity)))
  set S := max (max S₁ S₂) (max (max T₂ (T₃ + 1)) S₃) with hS
  set B := 10 * (C₁ + C₂) + 2 * H with hB
  have hB0 : 0 ≤ B := by positivity
  -- the zero near one late time
  have main (T : ℝ) (hT : S ≤ T) : ∃ (W : ℂ → ℂ) (x : ℝ), DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) 1, ‖W t - x‖ ≤ B * both₂ P R a b u T) ∧
      ‖W 0‖ ≤ 2 * (H + 1) * (T * u T + v T) ∧ (∀ t ∈ ball (0 : ℂ) 1, ‖W t‖ ≤ 1) ∧
      ‖W 0‖ ≤ 2 * ‖z T - y T‖ ∧ ∀ t : ℝ, |t| < 1 → ‖z (T + t) - y (T + t)‖ ≤ σ / 8 ∧ ‖W t‖ ≤ σ / 4 ∧
        weight P (T + t) (z (T + t)) ≠ 0 ∧
        Unit (curv P (T + t) (z (T + t))) σ ∧ Unit (curv R (T + t) (y (T + t))) σ ∧
        root (curv P (T + t) (z (T + t))) (W t) =
          -root (curv R (T + t) (y (T + t))) (W t + (z (T + t) - y (T + t))) := by
    simp only [hS, max_le_iff] at hT
    obtain ⟨⟨i1, i2⟩, ⟨i3, i4⟩, i5⟩ := hT
    obtain ⟨d1, k1, k2, ω, hω, hol, o1, o2⟩ := l1 T i1
    obtain ⟨d1', k1', k2', ω', hω', hol', o1', o2'⟩ := l2 T i2
    have hs := hS₃ T i5
    obtain ⟨u0, hab⟩ := hu T (by linarith)
    have hT0 : 0 < T := by linarith
    have hkc := hk T i3
    have hδc := hδ T i3
    have hvT := hv0 T
    set k := halfGap (posHalf P) (negHalf P) a T with hkd
    set k' := halfGap (posHalf R) (negHalf R) b T with hkd'
    set δ := Balance.slope (posHalf P) (negHalf P) a T with hδd
    set δ' := Balance.slope (posHalf R) (negHalf R) b T with hδd'
    set d := middle (posHalf P) (negHalf P) a T with hd
    set d' := middle (posHalf R) (negHalf R) b T with hd'
    have eδ : δ = d + a T / T := rfl
    have eδ' : δ' = d' + b T / T := rfl
    have hk0 : 0 < k := by linarith
    have hk0' : 0 < k' := by linarith
    have sv : spread (posHalf P) (negHalf P) a T ≤ v T := by
      have := h'.spread_nonneg T
      change _ ≤ spread (posHalf P) (negHalf P) a T + spread (posHalf R) (negHalf R) b T
      linarith
    have sv' : spread (posHalf R) (negHalf R) b T ≤ v T := by
      have := h.spread_nonneg T
      change _ ≤ spread (posHalf P) (negHalf P) a T + spread (posHalf R) (negHalf R) b T
      linarith
    set ε := (C₁ + C₂) * (v T + 1 / T) with hε
    have hT1 : 0 < 1 / T := by positivity
    have e1 : C₁ * tiny P a T ≤ ε := by
      have h1 : tiny P a T ≤ v T + 1 / T := add_le_add sv le_rfl
      have h2 : 0 ≤ tiny P a T := add_nonneg (h.spread_nonneg T) hT1.le
      exact mul_le_mul (by linarith) h1 h2 (by positivity)
    have e2 : C₂ * tiny R b T ≤ ε := by
      have h1 : tiny R b T ≤ v T + 1 / T := add_le_add sv' le_rfl
      have h2 : 0 ≤ tiny R b T := add_nonneg (h'.spread_nonneg T) hT1.le
      exact mul_le_mul (by linarith) h1 h2 (by positivity)
    let r : ℂ → ℂ := fun t ↦ (line P a j T t + ω t) - (line R b j T t + ω' t)
    set η := H * (v T + u T) with hη
    have uT : u T ≤ T * u T := le_mul_of_one_le_left u0 (by linarith)
    have small : |a T - b T| + η ≤ (H + 1) * (T * u T + v T) := by
      have h1 : H * (v T + u T) ≤ H * (T * u T + v T) :=
        mul_le_mul_of_nonneg_left (by linarith) hH0
      linarith
    have hη0 : 0 ≤ η := by positivity
    have s1 : |a T - b T| + η < σ / 8 := (small.trans_lt hs).trans_le (min_le_left _ _)
    have s2 : |a T - b T| ≤ 1 := by
      have := (small.trans_lt hs).trans_le (min_le_right _ _)
      linarith
    have dd : |d - d'| ≤ C' * v T + u T := by
      have h1 : d - d' = (δ - δ') - (a T - b T) / T := by rw [eδ, eδ']; ring
      have h2 : |(a T - b T) / T| ≤ u T := by
        rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0]; linarith
      rw [h1]
      exact (abs_sub _ _).trans (add_le_add hδc h2)
    have kk : |height j / k - height j / k'| ≤ 4 * q * C' / K ^ 2 * v T := by
      have h1 : height j / k - height j / k' = height j * (k' - k) / (k * k') := by field_simp
      have h3 : K ^ 2 / 4 ≤ k * k' := by nlinarith
      rw [h1, abs_div, abs_mul, abs_of_pos (mul_pos hk0 hk0'), abs_sub_comm]
      calc _ ≤ q * (C' * v T) / (K ^ 2 / 4) := by gcongr
        _ = _ := by field_simp
    have r2 (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ‖r t - ((a T - b T : ℝ) : ℂ)‖ ≤ η := by
      have h1 : r t - ((a T - b T : ℝ) : ℂ) = -((d - d' : ℝ) : ℂ) * t +
          ((height j / k - height j / k' : ℝ) : ℂ) * Complex.I + (ω t - ω' t) := by
        change (a T - d * t + (height j / k : ℝ) * Complex.I + ω t) -
          (b T - d' * t + (height j / k' : ℝ) * Complex.I + ω' t) - ((a T - b T : ℝ) : ℂ) = _
        push_cast
        ring
      have h2 : ‖-((d - d' : ℝ) : ℂ) * t‖ ≤ (C' * v T + u T) * 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul dd (mem_ball_zero_iff.mp ht).le (norm_nonneg _) (by positivity)
      have h3 : ‖ω t - ω' t‖ ≤ C₁ * v T + C₂ * v T := by
        refine (norm_sub_le _ _).trans (add_le_add ((o1 t ht).1.trans ?_) ((o1' t ht).1.trans ?_))
        · exact mul_le_mul_of_nonneg_left sv hC₁
        · exact mul_le_mul_of_nonneg_left sv' hC₂
      have h4 : H * (v T + u T) = (C' * v T + u T) + 4 * q * C' / K ^ 2 * v T +
          (C₁ * v T + C₂ * v T) + (v T + (H - 1) * u T) := by rw [hH]; ring
      have h5 : 0 ≤ (H - 1) * u T := mul_nonneg (by
        have : 0 ≤ C' + 4 * q * C' / K ^ 2 + C₁ + C₂ := by positivity
        linarith) u0
      rw [h1]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul _ Complex.I, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hη, h4]
      linarith
    have r1 (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ‖r t‖ ≤ |a T - b T| + η := by
      have h1 := norm_le_norm_add_norm_sub' (r t) ((a T - b T : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [r2 t ht]
    have hr : DifferentiableOn ℂ r (ball 0 1) := by
      refine DifferentiableOn.sub (DifferentiableOn.add ?_ hω) (DifferentiableOn.add ?_ hω')
      · unfold line; fun_prop
      · unfold line; fun_prop
    obtain ⟨W, x, hW, hW'⟩ := exists_zero (J₁ := shape P a j T ω) (J₂ := shape R b j T ω')
      (I₁ := model δ k) (I₂ := model δ' k') (r := r) (τ := 1) (η := η) (x₀ := a T - b T) (ε := ε) hσ
      hol hol' (fun t ht ↦ (o1 t ht).2.1) (fun t ht ↦ (o1' t ht).2.1) (model_unit hK d1 hk0 k2)
      (model_unit hK d1' hk0' k2') (model_conj δ k) (model_conj δ' k')
      (fun t ht s hs ↦ ((o1 t ht).2.2 s hs).trans e1)
      (fun t ht s hs ↦ ((o1' t ht).2.2 s hs).trans e2) (by positivity) hr
      (fun t ht ↦ (r1 t ht).trans s1.le) r2 (by linarith)
    have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    refine ⟨W, x, hW, fun t ht ↦ (hW' t ht).2.2.trans ?_, ?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · have h1 : |a T - b T| * ε ≤ (C₁ + C₂) * (v T + u T) := by
        have h2 : |a T - b T| * (1 / T) ≤ u T := by
          rw [mul_one_div, div_le_iff₀ hT0]; linarith
        have h3 : |a T - b T| * v T ≤ v T := mul_le_of_le_one_left hvT s2
        have h4 : |a T - b T| * ε = (C₁ + C₂) * (|a T - b T| * v T + |a T - b T| * (1 / T)) := by
          rw [hε]; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      change _ ≤ B * (v T + u T)
      rw [hB, hη]
      linarith
    · have h1 := (hW' 0 z0).1
      have h2 := r1 0 z0
      linarith
    · have h1 := (hW' t ht).1
      have h2 := r1 t ht
      have h3 : σ ≤ 1 := by
        rw [hσd, radius, div_le_one (by positivity)]
        linarith
      linarith
    · have h1 := (hW' 0 z0).1
      have e1 := (o2 0 (by simp)).1
      have e2 := (o2' 0 (by simp)).1
      rw [Complex.ofReal_zero, add_zero] at e1 e2
      have h2 : r 0 = z T - y T := by rw [← e1, ← e2]
      rwa [h2] at h1
    · have ht1 : (t : ℂ) ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, Complex.norm_real]
      obtain ⟨a1, a2, a3⟩ := o2 t ht
      obtain ⟨b1, b2, b3⟩ := o2' t ht
      have hrt : r t = z (T + t) - y (T + t) := by rw [← a1, ← b1]
      have h1 := r1 t ht1
      obtain ⟨c1, c2, -⟩ := hW' t ht1
      rw [← hrt, a3, b3]
      exact ⟨by linarith, by linarith, a2, (o1 t ht1).2.1, (o1' t ht1).2.1, c2⟩
  choose! W x hW hx hw0 hone htwo hreal using main
  -- the local solutions fit together
  have fit (T : ℝ) (hT : S + 1 < T) (t : ℝ) (ht : |t| < 1) : W T t = W (T + t) 0 := by
    have ht' := abs_lt.mp ht
    obtain ⟨a1, a2, -, a4, a5, a6⟩ := hreal T (by linarith) t ht
    obtain ⟨-, b2, -, -, -, b6⟩ := hreal (T + t) (by linarith) 0 (by simp)
    rw [Complex.ofReal_zero] at b2
    rw [add_zero, Complex.ofReal_zero] at b6
    exact zero_unique hσ a4 a5 a1 a2 b2 a6 b6
  obtain ⟨g1, g2⟩ := germ (w := fun T ↦ W T 0) (W := W) (S := S + 1)
    (fun T hT ↦ hW T (by linarith)) fit
  have hS2 : 2 ≤ S := n1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hS0 : T₀ ≤ S := m1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨fun T ↦ W T 0, fun T ↦ deriv (W T) 0, 2 * (H + 1) + 2 * B, S + 1, by positivity,
    by linarith, by linarith, g2, fun T hT ↦ ⟨htwo T (by linarith), W T, hW T (by linarith),
      hone T (by linarith), fit T hT⟩, fun T hT ↦ ?_⟩
  have hT' : S ≤ T := by linarith
  have hu' := hu T (by
    have : T₃ + 1 ≤ S := (le_max_right T₂ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    linarith)
  have hvT := hv0 T
  have hb0 : 0 ≤ both₂ P R a b u T := add_nonneg hvT hu'.1
  have hTu : 0 ≤ T * u T := mul_nonneg (by linarith) hu'.1
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨?_, g1 T hT, (hw0 T hT').trans ?_, ?_, (deriv_small (hW T hT') (hx T hT')).trans ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hreal T hT' 0 (by simp)
    rw [Complex.ofReal_zero] at a2 a6
    rw [add_zero] at a1 a3 a4 a5 a6
    have hT0 : T₀ ≤ T := by linarith
    refine tails_zero hP.pos.le hP.bound hR.bound (by linarith) (hc.left.zero T hT0)
      (hc.right.zero T hT0) (hc.weight T hT0) (hc.peak T hT0) a3 a4 a5
      (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr ?_) a6
    exact (norm_add_le _ _).trans_lt (by linarith)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have h1 := hx T hT' 0 z0
    have h2 := Complex.abs_im_le_norm (W T 0 - x T)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    refine (h2.trans h1).trans (mul_le_mul_of_nonneg_right ?_ hb0)
    linarith
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hb0

end MMSE.Two
