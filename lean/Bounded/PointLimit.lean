import Bounded.PointExists
import Bounded.Reflect

/-! The balance point of two halves with mass near both end points. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology

namespace MMSE.Bounded.Tilt

/-- Two halves of a law with end points `K` and `-K`. -/
structure Halves (p n : Measure ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  right : ∀ᵐ x ∂p, 0 ≤ x ∧ x ≤ K
  left : ∀ᵐ x ∂n, -K ≤ x ∧ x ≤ 0
  end_right : ∀ c < K, 0 < p (Ioi c)
  end_left : ∀ c < K, 0 < n (Iio (-c))

variable {p n : Measure ℝ} {K : ℝ}

theorem tmom_reflect (μ : Measure ℝ) (j : ℕ) (T y : ℝ) :
    tmom (μ.map Neg.neg) j (T, -y) = (-1) ^ j * tmom μ j (T, y) :=
  mom_reflect μ (fun _ ↦ y) j T

theorem excess_reflect (p n : Measure ℝ) (T y : ℝ) :
    excess (n.map Neg.neg) (p.map Neg.neg) (T, -y) = -excess p n (T, y) := by
  rw [excess, excess, tmom_reflect, tmom_reflect]; ring

namespace Halves

theorem abs_right (h : Halves p n K) : ∀ᵐ x ∂p, |x| ≤ K :=
  h.right.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1, h.pos], hx.2⟩

theorem abs_left (h : Halves p n K) : ∀ᵐ x ∂n, |x| ≤ K :=
  h.left.mono fun x hx ↦ abs_le.mpr ⟨hx.1, by linarith [hx.2, h.pos]⟩

theorem reflect (h : Halves p n K) : Halves (n.map Neg.neg) (p.map Neg.neg) K where
  pos := h.pos
  right := ae_reflect (measurableSet_Icc (a := (0 : ℝ)) (b := K))
    (h.left.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  left := ae_reflect (measurableSet_Icc (a := -K) (b := (0 : ℝ)))
    (h.right.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  end_right c hc := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    refine (h.end_left c hc).trans_le (measure_mono fun x hx ↦ ?_)
    simp only [mem_preimage, mem_Ioi, mem_Iio] at hx ⊢; linarith
  end_left c hc := by
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    refine (h.end_right c hc).trans_le (measure_mono fun x hx ↦ ?_)
    simp only [mem_preimage, mem_Ioi, mem_Iio] at hx ⊢; linarith

variable [IsFiniteMeasure p] [IsFiniteMeasure n]

omit [IsFiniteMeasure n] in
/-- Lower bound for a mass from the part above `c`. -/
theorem le_tmom (h : Halves p n K) {c T y E : ℝ}
    (hE : ∀ x, c < x → 0 ≤ x → x ≤ K → E ≤ T * (x ^ 2 / 2) + y * x) :
    p.real (Ioi c) * exp E ≤ tmom p 0 (T, y) := by
  have hi : Integrable (fun x ↦ exp (psi (fun _ ↦ y) T x)) p := by
    simpa using integrable_weight h.abs_right (fun _ ↦ y) 0 T
  rw [tmom, mom_zero]
  calc p.real (Ioi c) * exp E = ∫ _x in Ioi c, exp E ∂p := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Ioi c, exp (psi (fun _ ↦ y) T x) ∂p := by
        refine setIntegral_mono_ae_restrict (integrable_const _) hi.integrableOn ?_
        filter_upwards [ae_restrict_of_ae h.right, ae_restrict_mem measurableSet_Ioi] with x hx hc
        exact exp_le_exp.mpr (hE x hc hx.1 hx.2)
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun x ↦ (exp_pos _).le)

omit [IsFiniteMeasure p] in
/-- Upper bound for the mass of the left half. -/
theorem tmom_left_le (h : Halves p n K) {T y E : ℝ}
    (hE : ∀ x, -K ≤ x → x ≤ 0 → T * (x ^ 2 / 2) + y * x ≤ E) :
    tmom n 0 (T, y) ≤ n.real univ * exp E := by
  have hi : Integrable (fun x ↦ exp (psi (fun _ ↦ y) T x)) n := by
    simpa using integrable_weight h.abs_left (fun _ ↦ y) 0 T
  rw [tmom, mom_zero]
  calc _ ≤ ∫ _x, exp E ∂n := integral_mono_ae hi (integrable_const _)
        (h.left.mono fun x hx ↦ exp_le_exp.mpr (hE x hx.1 hx.2))
    _ = _ := by rw [integral_const, smul_eq_mul]

omit [IsFiniteMeasure n] in
theorem real_right_pos (h : Halves p n K) {c : ℝ} (hc : c < K) : 0 < p.real (Ioi c) :=
  ENNReal.toReal_pos (h.end_right c hc).ne' (measure_ne_top _ _)

omit [IsFiniteMeasure p] in
theorem mass_left_pos (h : Halves p n K) : 0 < n.real univ :=
  ENNReal.toReal_pos ((h.end_left 0 h.pos).trans_le (measure_mono (subset_univ _))).ne'
    (measure_ne_top _ _)

omit [IsFiniteMeasure n] in
theorem tmom_one_pos (h : Halves p n K) (w : ℝ × ℝ) : 0 < tmom p 1 w := by
  have hi := integrable_weight h.abs_right (fun _ ↦ w.2) 1 w.1
  have hK := h.pos
  change 0 < ∫ x, x ^ 1 * exp (psi (fun _ ↦ w.2) w.1 x) ∂p
  rw [integral_pos_iff_support_of_nonneg_ae
    (h.right.mono fun x hx ↦ mul_nonneg (pow_nonneg hx.1 1) (exp_pos _).le) hi]
  refine (h.end_right 0 hK).trans_le (measure_mono fun x hx ↦ ?_)
  have hx' : 0 < x := hx
  exact (mul_pos (pow_pos hx' 1) (exp_pos _)).ne'

/-- The excess increases with the argument. -/
theorem slope_pos (h : Halves p n K) (w : ℝ × ℝ) : 0 < tmom p 1 w - tmom n 1 w := by
  have h1 := h.tmom_one_pos w
  have h2 := h.reflect.tmom_one_pos (w.1, -w.2)
  rw [tmom_reflect] at h2
  change 0 < (-1) ^ 1 * tmom n 1 w at h2
  linarith

theorem strictMono_excess (h : Halves p n K) (T : ℝ) :
    StrictMono fun y ↦ excess p n (T, y) := by
  refine strictMono_of_hasDerivAt_pos (f' := fun y ↦ tmom p 1 (T, y) - tmom n 1 (T, y))
    (fun y ↦ ?_) fun y ↦ h.slope_pos _
  have h1 := (hasStrictFDerivAt_excess h.abs_right h.abs_left (T, y)).hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ (T, y)) (0, 1) y :=
    (hasDerivAt_const y T).prodMk (hasDerivAt_id y)
  exact (h1.comp_hasDerivAt y h2).congr_deriv (by simp)

theorem excess_pos_of_large (h : Halves p n K) (T : ℝ) : ∃ y, 0 < excess p n (T, y) := by
  have hK := h.pos
  have hP := h.real_right_pos (c := K / 2) (by linarith)
  have hN := h.mass_left_pos
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧
      n.real univ / p.real (Ioi (K / 2)) < exp (y * (K / 2) - |T| * K ^ 2) := by
    refine ⟨(|T| * K ^ 2 + n.real univ / p.real (Ioi (K / 2))) / (K / 2), by positivity, ?_⟩
    rw [div_mul_cancel₀ _ (by positivity), add_sub_cancel_left]
    linarith [add_one_le_exp (n.real univ / p.real (Ioi (K / 2)))]
  have hx2 {x : ℝ} (hx : |x| ≤ K) : |T * (x ^ 2 / 2)| ≤ |T| * K ^ 2 / 2 := by
    have h2 : x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    rw [abs_mul, abs_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity), mul_div_assoc]
    gcongr
  have h1 := h.le_tmom (c := K / 2) (T := T) (y := y) (E := y * (K / 2) - |T| * K ^ 2 / 2)
    fun x hx h0 hxK ↦ by
      have e1 := (abs_le.mp (hx2 (abs_le.mpr ⟨by linarith, hxK⟩))).1
      nlinarith
  have h2 := h.tmom_left_le (T := T) (y := y) (E := |T| * K ^ 2 / 2) fun x hx h0 ↦ by
    have e1 := (abs_le.mp (hx2 (abs_le.mpr ⟨hx, by linarith⟩))).2
    nlinarith
  refine ⟨y, ?_⟩
  rw [div_lt_iff₀ hP] at hy
  have h3 : exp (y * (K / 2) - |T| * K ^ 2 / 2) =
      exp (y * (K / 2) - |T| * K ^ 2) * exp (|T| * K ^ 2 / 2) := by
    rw [← exp_add]; congr 1; ring
  rw [h3] at h1
  have h4 := mul_lt_mul_of_pos_right hy (exp_pos (|T| * K ^ 2 / 2))
  rw [excess]
  linarith

/-- The balance point. -/
theorem exists_point (h : Halves p n K) :
    ∃ a : ℝ → ℝ, ∀ T y, excess p n (T, y) = 0 ↔ y = a T := by
  have key (T : ℝ) : ∃ y, excess p n (T, y) = 0 := by
    obtain ⟨y₁, h1⟩ := h.excess_pos_of_large T
    obtain ⟨y₂, h2⟩ := h.reflect.excess_pos_of_large T
    rw [← neg_neg y₂, excess_reflect] at h2
    have hc : Continuous fun y ↦ excess p n (T, y) :=
      ((continuous_tmom h.abs_right 0).sub (continuous_tmom h.abs_left 0)).comp (by fun_prop)
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0)
      ⟨-y₂, by linarith⟩ ⟨y₁, h1.le⟩
    exact ⟨y, hy⟩
  choose a ha using key
  exact ⟨a, fun T y ↦ ⟨fun hy ↦ (h.strictMono_excess T).injective (hy.trans (ha T).symm),
    fun hy ↦ by rw [hy, ha T]⟩⟩

/-- The excess is positive at `ε T` for late times. -/
theorem excess_pos_late (h : Halves p n K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, 0 < excess p n (T, ε * T) := by
  have hK := h.pos
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε / 2 ∧ θ ≤ K / 2 :=
    ⟨min (ε / 2) (K / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hP := h.real_right_pos (c := K - θ) (by linarith)
  have hN := h.mass_left_pos
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ K ^ 2 / 2 ∧ γ ≤ ε * K :=
    ⟨min (K ^ 2 / 2) (ε * K), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hlim : Tendsto (fun T : ℝ ↦ exp (γ * T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ0)
  filter_upwards [hlim.eventually_gt_atTop (n.real univ / p.real (Ioi (K - θ))),
    eventually_ge_atTop 0] with T hT hT0
  rw [div_lt_iff₀ hP] at hT
  have hc : K ^ 2 / 2 ≤ (K - θ) ^ 2 / 2 + ε * (K - θ) := by nlinarith
  have h1 := h.le_tmom (c := K - θ) (T := T) (y := ε * T) (E := T * (K ^ 2 / 2))
    fun x hx h0 hxK ↦ by
      have e1 : K ^ 2 / 2 ≤ x ^ 2 / 2 + ε * x := by nlinarith
      calc _ ≤ T * (x ^ 2 / 2 + ε * x) := mul_le_mul_of_nonneg_left e1 hT0
        _ = _ := by ring
  have h2 := h.tmom_left_le (T := T) (y := ε * T) (E := T * (K ^ 2 / 2 - γ)) fun x hx h0 ↦ by
    have e1 : x ^ 2 / 2 + ε * x ≤ K ^ 2 / 2 - γ := by
      by_cases hc : K / 2 ≤ ε
      · nlinarith
      · nlinarith
    calc _ = T * (x ^ 2 / 2 + ε * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 hT0
  have h3 : exp (T * (K ^ 2 / 2)) = exp (γ * T) * exp (T * (K ^ 2 / 2 - γ)) := by
    rw [← exp_add]; congr 1; ring
  rw [h3] at h1
  have h4 := mul_lt_mul_of_pos_right hT (exp_pos (T * (K ^ 2 / 2 - γ)))
  rw [excess]
  linarith

/-- The balance point grows more slowly than the time. -/
theorem point_small (h : Halves p n K) {a : ℝ → ℝ}
    (ha : ∀ T y, excess p n (T, y) = 0 ↔ y = a T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, |a T| ≤ ε * T := by
  filter_upwards [h.excess_pos_late hε, h.reflect.excess_pos_late hε] with T h1 h2
  rw [← neg_neg (ε * T), excess_reflect, ← (ha T (a T)).mpr rfl] at h2
  rw [← (ha T (a T)).mpr rfl] at h1
  have e1 := (h.strictMono_excess T).lt_iff_lt.mp h1
  have e2 : excess p n (T, -(ε * T)) < excess p n (T, a T) := by
    rw [(ha T (a T)).mpr rfl] at h2 ⊢; linarith
  have e3 := (h.strictMono_excess T).lt_iff_lt.mp e2
  exact abs_le.mpr ⟨e3.le, e1.le⟩

end Halves

end MMSE.Bounded.Tilt
