import Bounded.Variance
import Bounded.Future

/-! One end of a law under exponential weights: concentration, the size of the variance for an
isolated end and for an end that is not isolated, and the third moment. -/

noncomputable section
open MeasureTheory Real Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt

/-- A finite law on `[0, K]` with the end `K` in its support. -/
structure Edge (μ : Measure ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ K
  tip : ∀ c < K, 0 < μ (Ioi c)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {K : ℝ} {α : ℝ → ℝ}

omit [IsFiniteMeasure μ] in
theorem Edge.abs (h : Edge μ K) : ∀ᵐ x ∂μ, |x| ≤ K := by
  filter_upwards [h.bound] with x hx
  rw [abs_of_nonneg hx.1]; exact hx.2

omit [IsFiniteMeasure μ] in
theorem Edge.ne (h : Edge μ K) : NeZero μ := ⟨fun h0 ↦ by
  have := h.tip 0 h.pos
  rw [h0] at this
  simp at this⟩

/-- The total weight. -/
theorem mom_exp (μ : Measure ℝ) (α : ℝ → ℝ) (T : ℝ) : mom μ α 0 T = ∫ x, exp (psi α T x) ∂μ := by
  simp only [mom, pow_zero, one_mul]

theorem Edge.int (h : Edge μ K) (α : ℝ → ℝ) (T : ℝ) : Integrable (fun x ↦ exp (psi α T x)) μ := by
  simpa using integrable_weight h.abs α 0 T

theorem Edge.int_mul (h : Edge μ K) (α : ℝ → ℝ) (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ g x * exp (psi α T x)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := K)).exists_bound_of_continuousOn hg.continuousOn
  refine (h.int α T).bdd_mul (c := C) hg.aestronglyMeasurable ?_
  filter_upwards [h.bound] with x hx using hC x hx

theorem psi_sub (α : ℝ → ℝ) (T x y : ℝ) :
    psi α T x - psi α T y = (x - y) * (T * (x + y) / 2 + α T) := by
  unfold psi; ring

omit [IsFiniteMeasure μ] in
theorem eventually_shift (hα : Tendsto (fun T ↦ α T / T) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁, 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → |α T| ≤ ε * T := by
  have h1 := hα.abs
  rw [abs_zero] at h1
  obtain ⟨S, hS⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds hε))
  refine ⟨max S 1, le_max_right _ _, fun T hT ↦ ?_⟩
  have hT0 : 0 < T := by linarith [(le_max_right S 1).trans hT]
  have := hS T ((le_max_left _ _).trans hT)
  rw [abs_div, abs_of_pos hT0, div_lt_iff₀ hT0] at this
  exact this.le

/-- **The weight concentrates at the end.** -/
theorem Edge.concentrate (h : Edge μ K) (hα : Tendsto (fun T ↦ α T / T) atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) (hηK : η < K) : ∃ c C T₁, 0 < c ∧ 0 ≤ C ∧ 1 ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      ∫ x in Iic (K - η), exp (psi α T x) ∂μ ≤ C * exp (-(c * T)) * mom μ α 0 T := by
  have hK := h.pos
  obtain ⟨T₁, hT₁, ha⟩ := eventually_shift hα (ε := K / 8) (by positivity)
  set B := Ioi (K - η / 2) with hB
  have hμB : 0 < μ.real B := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨h.tip _ (by linarith), measure_lt_top _ _⟩
  refine ⟨η * K / 16, μ.real univ / μ.real B, T₁, by positivity, by positivity, hT₁, fun T hT ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have ha' := abs_le.mp (ha T hT)
  set I := ∫ x in Iic (K - η), exp (psi α T x) ∂μ with hI
  set e := exp (-(η * K / 16 * T)) with he
  have key (y : ℝ) (hy : y ∈ B) (hyK : y ≤ K) : I ≤ μ.real univ * e * exp (psi α T y) := by
    have hy' : K - η / 2 < y := hy
    have h1 : I ≤ ∫ _ in Iic (K - η), e * exp (psi α T y) ∂μ := by
      refine integral_mono_ae (h.int α T).integrableOn (integrable_const _) ?_
      filter_upwards [ae_restrict_of_ae h.bound, ae_restrict_mem measurableSet_Iic] with x hx hx2
      have hx3 : x ≤ K - η := hx2
      rw [he, ← exp_add]
      refine exp_le_exp.mpr ?_
      have h2 := psi_sub α T x y
      have h3 : K / 2 ≤ x + y := by linarith [hx.1]
      have h4 : T * K / 8 ≤ T * (x + y) / 2 + α T := by nlinarith
      have h5 : η / 2 ≤ y - x := by linarith
      have h6 := mul_le_mul h5 h4 (by positivity) (by linarith)
      linarith
    refine h1.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (by positivity)
  have h1 : ∫ _ in B, I ∂μ ≤ ∫ y in B, μ.real univ * e * exp (psi α T y) ∂μ := by
    refine integral_mono_ae (integrable_const _) ((h.int α T).integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae h.bound, ae_restrict_mem measurableSet_Ioi] with y hy hy2
    exact key y hy2 hy.2
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at h1
  have h2 : ∫ y in B, exp (psi α T y) ∂μ ≤ mom μ α 0 T := by
    rw [mom_exp]
    exact setIntegral_le_integral (h.int α T) (Eventually.of_forall fun x ↦ (exp_pos _).le)
  have h3 : μ.real B * I ≤ μ.real univ * e * mom μ α 0 T :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [show μ.real univ / μ.real B * e * mom μ α 0 T = μ.real univ * e * mom μ α 0 T / μ.real B by
    ring, le_div_iff₀ hμB]
  linarith

/-- The variance is at most the mean square distance to any point. -/
theorem Edge.var_le (h : Edge μ K) (α : ℝ → ℝ) (T m : ℝ) :
    var μ α T * mom μ α 0 T ≤ ∫ x, (x - m) ^ 2 * exp (psi α T x) ∂μ := by
  have := h.ne
  have h0 := mom_zero_pos h.abs α T
  have i0 := integrable_weight h.abs α 0 T
  have i1 := integrable_weight h.abs α 1 T
  have i2 := integrable_weight h.abs α 2 T
  have e : ∫ x, (x - m) ^ 2 * exp (psi α T x) ∂μ =
      mom μ α 2 T - 2 * m * mom μ α 1 T + m ^ 2 * mom μ α 0 T := by
    have e1 : ∫ x, (x - m) ^ 2 * exp (psi α T x) ∂μ = ∫ x, ((x ^ 2 * exp (psi α T x) -
        2 * m * (x ^ 1 * exp (psi α T x))) + m ^ 2 * (x ^ 0 * exp (psi α T x))) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by beta_reduce; ring)
    have i12 : Integrable (fun x ↦ x ^ 2 * exp (psi α T x) - 2 * m * (x ^ 1 * exp (psi α T x))) μ :=
      i2.sub (i1.const_mul _)
    rw [e1, integral_add i12 (i0.const_mul _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have e2 : var μ α T * mom μ α 0 T = mom μ α 2 T - mean μ α T ^ 2 * mom μ α 0 T := by
    rw [var, sub_mul, div_mul_cancel₀ _ h0.ne']
  have e3 : mom μ α 1 T = mean μ α T * mom μ α 0 T := by rw [mean, div_mul_cancel₀ _ h0.ne']
  rw [e, e2, e3]
  nlinarith [mul_nonneg (sq_nonneg (mean μ α T - m)) h0.le]

/-- **An isolated end.** -/
theorem Edge.isolated (h : Edge μ K) (hα : Tendsto (fun T ↦ α T / T) atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) (hηK : η < K) (hi : μ (Ioo (K - η) K) = 0) : ∃ c C T₁, 0 < c ∧ 0 ≤ C ∧ 1 ≤ T₁ ∧
      ∀ T, T₁ ≤ T → var μ α T ≤ C * exp (-(c * T)) := by
  have := h.ne
  obtain ⟨c, C, T₁, hc, hC, hT₁, hb⟩ := h.concentrate hα hη hηK
  refine ⟨c, K ^ 2 * C, T₁, hc, by positivity, hT₁, fun T hT ↦ ?_⟩
  have h0 := mom_zero_pos h.abs α T
  refine le_of_mul_le_mul_right ((h.var_le α T K).trans ?_) h0
  have h1 : ∀ᵐ x ∂μ, x ∉ Iic (K - η) → (x - K) ^ 2 * exp (psi α T x) = 0 := by
    filter_upwards [h.bound, measure_eq_zero_iff_ae_notMem.mp hi] with x hx hx2 hx3
    have h2 : K - η < x := not_le.mp hx3
    have h3 : x = K := le_antisymm hx.2 (not_lt.mp fun h4 ↦ hx2 ⟨h2, h4⟩)
    rw [h3, sub_self]; ring
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h1]
  have h2 : ∫ x in Iic (K - η), (x - K) ^ 2 * exp (psi α T x) ∂μ ≤
      ∫ x in Iic (K - η), K ^ 2 * exp (psi α T x) ∂μ := by
    refine integral_mono_ae (h.int_mul α T (g := fun x ↦ (x - K) ^ 2) (by fun_prop)).integrableOn
      ((h.int α T).integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae h.bound] with x hx
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    nlinarith [hx.1, hx.2, h.pos]
  rw [integral_const_mul] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left (hb T hT) (sq_nonneg K)).trans (le_of_eq ?_))
  ring

/-- **An end that is not isolated.** The variance is not exponentially small. -/
theorem Edge.wide (h : Edge μ K) (hα : Tendsto (fun T ↦ α T / T) atTop (𝓝 0))
    (hi : ∀ η, 0 < η → η < K → 0 < μ (Ioo (K - η) K)) {ε : ℝ} (hε : 0 < ε) : ∃ c T₁, 0 < c ∧
      1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → c * exp (-(ε * T)) ≤ var μ α T := by
  have := h.ne
  have hK := h.pos
  set η := min (K / 2) (ε / (2 * K)) with hη
  have hη0 : 0 < η := by positivity
  have hηK : η < K := (min_le_left _ _).trans_lt (by linarith)
  have hηε : 2 * K * η ≤ ε := by
    have := min_le_right (K / 2) (ε / (2 * K))
    rw [← hη, le_div_iff₀ (by positivity)] at this
    linarith
  -- a piece away from the end
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ, 0 < δ ∧ 0 < μ (Ioc (K - η) (K - δ)) := by
    by_contra! hcon
    have h1 : Ioo (K - η) K ⊆ ⋃ n : ℕ, Ioc (K - η) (K - 1 / ((n : ℝ) + 1)) := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
      exact mem_iUnion.mpr ⟨n, hx.1, by linarith⟩
    have h2 : μ (Ioo (K - η) K) = 0 := measure_mono_null h1 (measure_iUnion_null fun n ↦
      le_antisymm (hcon _ (by positivity)) (zero_le _))
    exact (hi η hη0 hηK).ne' h2
  have hδη : δ < η := by
    by_contra! h1
    rw [Ioc_eq_empty (by linarith)] at hδ1
    simp at hδ1
  set A := Ioc (K - η) (K - δ) with hA
  set B := Ioi (K - δ / 2) with hB
  have rp {s : Set ℝ} (hs : 0 < μ s) : 0 < μ.real s := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨hs, measure_lt_top _ _⟩
  have hA0 := rp hδ1
  have hB0 := rp (h.tip (K - δ / 2) (by linarith))
  have hU : 0 < μ.real univ := hA0.trans_le (measureReal_mono (subset_univ _))
  obtain ⟨T₁, hT₁, ha⟩ := eventually_shift hα (ε := K / 2) (by positivity)
  set m₀ := min (μ.real A) (μ.real B) with hm₀
  have hm0 : 0 < m₀ := lt_min hA0 hB0
  refine ⟨(δ / 4) ^ 2 * m₀ / μ.real univ, T₁, by positivity, hT₁, fun T hT ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have ha' := abs_le.mp (ha T hT)
  have h0 := mom_zero_pos h.abs α T
  set w := exp (psi α T K) with hw
  have top (x : ℝ) (hx : 0 ≤ x ∧ x ≤ K) : exp (psi α T x) ≤ w := by
    refine exp_le_exp.mpr ?_
    have h2 := psi_sub α T x K
    have h3 : 0 ≤ T * (x + K) / 2 + α T := by nlinarith [hx.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) h3]
  have bot (x : ℝ) (hx : 0 ≤ x ∧ x ≤ K) (hx2 : K - η ≤ x) : exp (-(ε * T)) * w ≤ exp (psi α T x) := by
    rw [hw, ← exp_add]
    refine exp_le_exp.mpr ?_
    have h2 := psi_sub α T K x
    have h3 : T * (K + x) / 2 + α T ≤ 2 * K * T := by nlinarith [hx.2]
    have h4 : (K - x) * (T * (K + x) / 2 + α T) ≤ η * (2 * K * T) := by
      refine (mul_le_mul_of_nonneg_left h3 (by linarith [hx.2])).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : η * (2 * K * T) ≤ ε * T := by nlinarith
    linarith
  have hmass : mom μ α 0 T ≤ μ.real univ * w := by
    rw [mom_exp]
    refine (integral_mono_ae (h.int α T) (integrable_const w) ?_).trans (le_of_eq ?_)
    · filter_upwards [h.bound] with x hx using top x hx
    · rw [integral_const, smul_eq_mul]
  set m := mean μ α T with hm
  have piece {s : Set ℝ} (hs : MeasurableSet s) (hs2 : ∀ x ∈ s, K - η ≤ x)
      (hs3 : ∀ x ∈ s, (δ / 4) ^ 2 ≤ (x - m) ^ 2) (hs4 : m₀ ≤ μ.real s) :
      (δ / 4) ^ 2 * m₀ * (exp (-(ε * T)) * w) ≤ ∫ x, (x - m) ^ 2 * exp (psi α T x) ∂μ := by
    have hi := h.int_mul α T (g := fun x ↦ (x - m) ^ 2) (by fun_prop)
    have h1 : ∫ _ in s, (δ / 4) ^ 2 * (exp (-(ε * T)) * w) ∂μ ≤
        ∫ x in s, (x - m) ^ 2 * exp (psi α T x) ∂μ := by
      refine integral_mono_ae (integrable_const _) hi.integrableOn ?_
      filter_upwards [ae_restrict_of_ae h.bound, ae_restrict_mem hs] with x hx hx2
      exact mul_le_mul (hs3 x hx2) (bot x hx (hs2 x hx2)) (by positivity) (sq_nonneg _)
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 := setIntegral_le_integral (s := s) hi (Eventually.of_forall fun x ↦ by positivity)
    have h3 : m₀ * ((δ / 4) ^ 2 * (exp (-(ε * T)) * w)) ≤
        μ.real s * ((δ / 4) ^ 2 * (exp (-(ε * T)) * w)) :=
      mul_le_mul_of_nonneg_right hs4 (by positivity)
    linarith
  have key : (δ / 4) ^ 2 * m₀ * (exp (-(ε * T)) * w) ≤ ∫ x, (x - m) ^ 2 * exp (psi α T x) ∂μ := by
    rcases le_total m (K - 3 * δ / 4) with h1 | h1
    · refine piece (s := B) measurableSet_Ioi (fun x hx ↦ ?_) (fun x hx ↦ ?_) (min_le_right _ _)
      · have : K - δ / 2 < x := hx
        linarith
      · have : K - δ / 2 < x := hx
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · refine piece (s := A) measurableSet_Ioc (fun x hx ↦ hx.1.le) (fun x hx ↦ ?_) (min_le_left _ _)
      have h2 : (x - m) ^ 2 = (m - x) ^ 2 := by ring
      rw [h2]
      exact pow_le_pow_left₀ (by positivity) (by linarith [hx.2]) 2
  rw [var_eq h.abs, le_div_iff₀ h0]
  refine le_trans ?_ key
  calc _ ≤ (δ / 4) ^ 2 * m₀ / μ.real univ * exp (-(ε * T)) * (μ.real univ * w) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by field_simp

/-- **The third moment** is small compared with the variance, up to an exponentially small term. -/
theorem Edge.third (h : Edge μ K) (hα : Tendsto (fun T ↦ α T / T) atTop (𝓝 0))
    (hm : Tendsto (mean μ α) atTop (𝓝 K)) {ε : ℝ} (hε : 0 < ε) : ∃ c C T₁, 0 < c ∧ 0 ≤ C ∧
      1 ≤ T₁ ∧ ∀ T, T₁ ≤ T → (∫ x, |x - mean μ α T| ^ 3 * exp (psi α T x) ∂μ) / mom μ α 0 T ≤
        ε * var μ α T + C * exp (-(c * T)) := by
  have := h.ne
  have hK := h.pos
  set η := min (K / 2) (ε / 2) with hη
  have hη0 : 0 < η := by positivity
  have hηK : η < K := (min_le_left _ _).trans_lt (by linarith)
  have hηε : η ≤ ε / 2 := min_le_right _ _
  obtain ⟨c, C, T₁, hc, hC, hT₁, hb⟩ := h.concentrate hα hη0 hηK
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hm.eventually (Metric.closedBall_mem_nhds K
    (show 0 < ε / 2 by positivity)))
  refine ⟨c, K ^ 3 * C, max T₁ T₂, hc, by positivity, hT₁.trans (le_max_left _ _), fun T hT ↦ ?_⟩
  have h0 := mom_zero_pos h.abs α T
  have hm' := hT₂ T ((le_max_right _ _).trans hT)
  rw [Real.dist_eq] at hm'
  have hm2 := abs_le.mp hm'
  set m := mean μ α T with hmd
  have hmK := abs_mean_le h.abs α T
  have hm0 : 0 ≤ m := by
    rw [hmd, mean]
    refine div_nonneg (integral_nonneg_of_ae ?_) h0.le
    filter_upwards [h.bound] with x hx
    simp only [pow_one]
    exact mul_nonneg hx.1 (exp_pos _).le
  have i3 := h.int_mul α T (g := fun x ↦ |x - m| ^ 3) (by fun_prop)
  have i2 := h.int_mul α T (g := fun x ↦ (x - m) ^ 2) (by fun_prop)
  have iA : Integrable ((Iic (K - η)).indicator fun x ↦ K ^ 3 * exp (psi α T x)) μ :=
    ((h.int α T).const_mul _).indicator measurableSet_Iic
  have h1 : ∫ x, |x - m| ^ 3 * exp (psi α T x) ∂μ ≤ ∫ x, (ε * ((x - m) ^ 2 * exp (psi α T x)) +
      (Iic (K - η)).indicator (fun x ↦ K ^ 3 * exp (psi α T x)) x) ∂μ := by
    refine integral_mono_ae i3 ((i2.const_mul ε).add iA) ?_
    filter_upwards [h.bound] with x hx
    have hw := exp_pos (psi α T x)
    by_cases hx2 : x ∈ Iic (K - η)
    · rw [indicator_of_mem hx2]
      have h2 : |x - m| ≤ K := by
        rw [abs_le]
        have := (abs_le.mp hmK).2
        constructor <;> linarith [hx.1, hx.2]
      have h3 : |x - m| ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
      have h4 := mul_le_mul_of_nonneg_right h3 hw.le
      have h5 : 0 ≤ ε * ((x - m) ^ 2 * exp (psi α T x)) := by positivity
      linarith
    · rw [indicator_of_notMem hx2, add_zero]
      have h2 : K - η < x := not_le.mp hx2
      have h3 : |x - m| ≤ ε := by
        rw [abs_le]
        constructor <;> linarith [hx.2]
      have h4 : |x - m| ^ 3 = |x - m| * (x - m) ^ 2 := by rw [← sq_abs (x - m)]; ring
      rw [h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) hw.le
  rw [integral_add (i2.const_mul ε) iA, integral_const_mul, integral_indicator measurableSet_Iic,
    integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (hb T ((le_max_left _ _).trans hT))
    (by positivity : 0 ≤ K ^ 3)
  have h3 : ∫ x, (x - m) ^ 2 * exp (psi α T x) ∂μ = var μ α T * mom μ α 0 T := by
    rw [var_eq h.abs, div_mul_cancel₀ _ h0.ne']
  rw [h3] at h1
  rw [div_le_iff₀ h0]
  refine h1.trans ?_
  rw [add_mul]
  refine add_le_add (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))

end MMSE.Two
