import Bounded.Index
import Bounded.FlowLaw

/-! The transform near the balance point, at complex times. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- One half at complex times, written with the tilted law. -/
theorem cheat_half (p : Measure ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (S a d k : ℝ) (t u : ℂ)
    (h0 : ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂p ≠ 0) :
    cheat p (S + t) (a - d * t + u) =
      (∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂p : ℝ) *
        Complex.exp (d * u + t * ((k ^ 2 - d ^ 2) / 2 : ℝ)) * (Complex.exp (σ * k * u) *
          cfactor (p.tilted fun x ↦ S * (x ^ 2 / 2) + a * x) σ k (d + σ * k) t u) := by
  set W := ∫ x, exp (S * (x ^ 2 / 2) + a * x) ∂p with hW
  have h0' : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  unfold cfactor cheat expInt
  rw [integral_tilted_mul, ← mul_assoc, const_mul_integral, ← hW]
  clear_value W
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  push_cast
  rw [one_mul, one_mul]
  have e : ((σ : ℂ)) ^ 2 = 1 := by exact_mod_cast hσ
  have h1 : Complex.exp ((S + t) * (0 * x + x ^ 2 / 2) + (a - d * t + u) * x) =
      Complex.exp (d * u + t * ((k ^ 2 - d ^ 2) / 2)) * Complex.exp (σ * k * u) *
        (Complex.exp (S * (x ^ 2 / 2) + a * x) *
          Complex.exp (t * (σ * k * (x - (d + σ * k)) + (x - (d + σ * k)) ^ 2 / 2) +
            u * (x - (d + σ * k)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (t * k ^ 2 / 2) * e
  rw [h1]
  field_simp

namespace Balance

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

/-- Half of the sum of the two conditional means. -/
def middle (p n : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ := (mean p a T + mean n a T) / 2

/-- The transform near the balance point without its size and its linear exponential. -/
def frame (p n : Measure ℝ) (a : ℝ → ℝ) (T : ℝ) (t u : ℂ) : ℂ :=
  both (halfGap p n a T) (cfactor (lawAt p a T) 1 (halfGap p n a T) (mean p a T))
    (cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 (halfGap p n a T)
      (mean (n.map Neg.neg) (fun T ↦ -a T) T)) t u

theorem cfactor_reflect (μ : Measure ℝ) (k m : ℝ) (t u : ℂ) :
    cfactor (μ.map Neg.neg) 1 k (-m) t (-u) = cfactor μ (-1) k m t u := by
  unfold cfactor expInt
  rw [integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-- The two halves together at a complex time. -/
theorem cheat_frame (h : Balance p n K b a a') {T : ℝ} (hT : b < T) (t u : ℂ) :
    cheat p (T + t) (a T - middle p n a T * t + u) +
      cheat n (T + t) (a T - middle p n a T * t + u) =
      mom p a 0 T * Complex.exp (middle p n a T * u +
        t * ((halfGap p n a T ^ 2 - middle p n a T ^ 2) / 2 : ℝ)) * frame p n a T t u := by
  have h0 : mom p a 0 T ≠ 0 := (mom_zero_pos h.abs_right a T).ne'
  have e1 (ρ : Measure ℝ) : mom ρ a 0 T = ∫ x, exp (T * (x ^ 2 / 2) + a T * x) ∂ρ := mom_zero ρ a T
  have h0' : mom n a 0 T ≠ 0 := by rwa [h.equal T hT]
  have h1 := cheat_half p (σ := 1) (by norm_num) T (a T) (middle p n a T) (halfGap p n a T) t u
    (by rwa [← e1])
  have h2 := cheat_half n (σ := -1) (by norm_num) T (a T) (middle p n a T) (halfGap p n a T) t u
    (by rwa [← e1])
  have m1 : middle p n a T + 1 * halfGap p n a T = mean p a T := by rw [middle, halfGap]; ring
  have m2 : middle p n a T + -1 * halfGap p n a T = mean n a T := by rw [middle, halfGap]; ring
  rw [m1, ← e1] at h1
  rw [m2, ← e1, h.equal T hT] at h2
  rw [h1, h2, frame, both, refl, mean_reflect, lawAt_reflect, cfactor_reflect]
  change _ = _ * (_ * cfactor (p.tilted fun x ↦ T * (x ^ 2 / 2) + a T * x) _ _ _ _ _ +
    _ * cfactor (n.tilted fun x ↦ T * (x ^ 2 / 2) + a T * x) _ _ _ _ _)
  push_cast
  rw [one_mul, neg_one_mul]
  ring

/-- Near the balance point the transform is a hyperbolic cosine up to the variances, uniformly
for bounded complex times. -/
theorem frame_near (h : Balance p n K b a a') (U r : ℝ) : ∃ C T₁, 0 ≤ C ∧ b < T₁ ∧
    ∀ T, T₁ ≤ T → K / 2 ≤ halfGap p n a T ∧ halfGap p n a T ≤ 2 * K ∧
      ∀ t u : ℂ, ‖t‖ ≤ r → ‖u‖ ≤ U →
        ‖frame p n a T t u - 2 * Complex.cosh (halfGap p n a T * u)‖ ≤ C * spread p n a T := by
  have hK := h.pos
  obtain ⟨q, hq1, hqU⟩ : ∃ q : ℝ, 1 ≤ q ∧ U + K / 4 * r ≤ K / 4 * q := by
    refine ⟨max 1 (4 * U / K + r), le_max_left _ _, ?_⟩
    have h1 : 4 * U / K + r ≤ max 1 (4 * U / K + r) := le_max_right _ _
    have h2 : 4 * U / K ≤ max 1 (4 * U / K + r) - r := by linarith
    rw [div_le_iff₀ hK] at h2
    linarith
  obtain ⟨T₁, hT₁, hl⟩ := h.late (η := K / 8) (by positivity)
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = 3 * q * exp ((2 * K * (K + K / 8) + K ^ 2) * (2 * q)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = twoCost K (K / 8) * (q * E) := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF, twoCost]; positivity
  have hsm : ∀ᶠ T in atTop, spread p n a T < 1 / F :=
    h.tendsto_spread.eventually_lt_const (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hsm
  refine ⟨4 * exp (2 * K * U) * F, max (T₁ + 2 * q + 1) T₂, by positivity,
    lt_max_of_lt_left (by linarith), fun T hT ↦ ?_⟩
  have hT1 : T₁ + 2 * q + 1 ≤ T := (le_max_left _ _).trans hT
  have hTs := hT₂ T ((le_max_right _ _).trans hT)
  obtain ⟨-, m1, m2⟩ := hl T (by linarith)
  have m1' := abs_le.mp m1
  have m2' := abs_le.mp m2
  have hk1 : K / 2 ≤ halfGap p n a T := by rw [halfGap]; linarith
  have hk2 : halfGap p n a T ≤ 2 * K := by rw [halfGap]; linarith
  refine ⟨hk1, hk2, fun t u ht hu ↦ ?_⟩
  have hU0 : 0 ≤ U := (norm_nonneg u).trans hu
  have hA : ∀ s ∈ Icc (T - q - 1) (T + q), |a' s| ≤ K / 8 ∧ K ≤ mean p a s - mean n a s :=
    fun s hs ↦ by
      obtain ⟨l1, l2, l3⟩ := hl s (by linarith [hs.1])
      exact ⟨l1, by linarith [(abs_le.mp l2).1, (abs_le.mp l3).2]⟩
  have hI := h.window_le_spread (T := T) hq1 (by linarith) fun t ht ↦ (hl t (by linarith [ht.1])).1
  rw [← hE] at hI
  have hcost : twoCost K (K / 8) * (q * ∫ s in (T - q - 1)..(T + q), spread p n a s) ≤
      F * spread p n a T := by
    have hc : 0 < twoCost K (K / 8) := by rw [twoCost]; positivity
    calc _ ≤ twoCost K (K / 8) * (q * (E * spread p n a T)) := by gcongr
      _ = _ := by rw [hF]; ring
  have hFs : F * spread p n a T ≤ 1 := by
    rw [lt_div_iff₀ hF0] at hTs; linarith
  have hu' (v : ℂ) (hv : ‖v‖ = ‖u‖) : ‖v‖ + K / 4 * ‖t‖ ≤ K / 4 * q := by
    rw [hv]; nlinarith
  have n1 := h.near_right hq1 (by linarith) hA (κ := K / 4) (by positivity) (by linarith)
    (hu' u rfl) (hcost.trans hFs)
  have n2 := h.near_left hq1 (by linarith) hA (κ := K / 4) (by positivity) (by linarith)
    (hu' (-u) (norm_neg u)) (hcost.trans hFs)
  rw [frame, both, refl]
  change ‖cfactor (lawAt p a T) 1 (halfGap p n a T) (mean p a T) t u - 1‖ ≤ _ at n1
  change ‖cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 (halfGap p n a T)
    (mean (n.map Neg.neg) (fun T ↦ -a T) T) t (-u) - 1‖ ≤ _ at n2
  generalize cfactor (lawAt p a T) 1 (halfGap p n a T) (mean p a T) t u = g at *
  generalize cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) T) 1 (halfGap p n a T)
    (mean (n.map Neg.neg) (fun T ↦ -a T) T) t (-u) = G at *
  generalize halfGap p n a T = k at *
  have hexp (σ : ℂ) (hσ : ‖σ‖ = k) : ‖Complex.exp (σ * u)‖ ≤ exp (2 * K * U) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
    rw [norm_mul, hσ]
    exact mul_le_mul hk2 hu (norm_nonneg _) (by positivity)
  have hk0 : 0 ≤ k := by linarith
  have b1 := hexp k (by rw [Complex.norm_real, Real.norm_of_nonneg hk0])
  have b2 := hexp (-k) (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hk0])
  have e1 : Complex.exp (k * u) * g + Complex.exp (-k * u) * G - 2 * Complex.cosh (k * u) =
      Complex.exp (k * u) * (g - 1) + Complex.exp (-k * u) * (G - 1) := by
    rw [Complex.cosh, ← neg_mul]
    ring
  have hn1 := n1.trans (mul_le_mul_of_nonneg_left hcost zero_le_two)
  have hn2 := n2.trans (mul_le_mul_of_nonneg_left hcost zero_le_two)
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have f1 := mul_le_mul b1 hn1 (norm_nonneg _) (exp_pos _).le
  have f2 := mul_le_mul b2 hn2 (norm_nonneg _) (exp_pos _).le
  linarith

/-- The frame is entire in both variables. -/
theorem heat_frame (h : Balance p n K b a a') (T : ℝ) :
    Heat (frame p n a T) 0 (-((halfGap p n a T : ℂ) ^ 2 / 2)) univ univ := by
  have := neZero_neg n
  have h1 : ∀ᵐ x ∂(n.map Neg.neg), |x| ≤ K := h.reflect.abs_right
  have := lawAt_prob h.abs_right a T
  have := lawAt_prob h1 (fun T ↦ -a T) T
  have h2 := heat_cfactor (lawAt_ae h.abs_right a T) 1 (halfGap p n a T) (mean p a T)
  have h3 := heat_cfactor (lawAt_ae h1 (fun T ↦ -a T) T) 1 (halfGap p n a T)
    (mean (n.map Neg.neg) (fun T ↦ -a T) T)
  rw [one_mul] at h2 h3
  have h4 := h2.twist isOpen_univ
  have h5 := h3.reflect.twist isOpen_univ
  rw [neg_sq] at h5
  exact h4.add h5 isOpen_univ isOpen_univ

end Balance

end MMSE.Bounded.Tilt
