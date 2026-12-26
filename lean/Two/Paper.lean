import Two.Final
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! Two statements in the form in which the article gives them: the laws are congruent or have
infinitely many common indices, and laws with infinitely many common indices are equal. The
definitions of the balance point, of the index of a zero and of a common index are the ones of the
article. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace MMSE.Article
open Symm SamplingLaw.CompactLaw Low Bounded.Tilt

/-- The common indices of two laws. -/
def indices (P R : Measure ℝ) (a b : ℝ → ℝ) : Set ℤ :=
  {j | ∃ (z y : ℝ → ℂ) (C T₁ : ℝ), Common P R a b j j z y C T₁}

theorem infinite_of_shared {P R : Measure ℝ} {a b : ℝ → ℝ} (h : Shared P R a b) :
    (indices P R a b).Infinite := by
  intro hf
  obtain ⟨J, hJ, hc⟩ := h (hf.toFinset.card + 1)
  have : J ⊆ hf.toFinset := fun j hj ↦ hf.mem_toFinset.mpr (hc j hj)
  have := Finset.card_le_card this
  omega

theorem shared_of_infinite {P R : Measure ℝ} {a b : ℝ → ℝ} (h : (indices P R a b).Infinite) :
    Shared P R a b := by
  intro N
  obtain ⟨J, hJ, hN⟩ := h.exists_subset_card_eq N
  exact ⟨J, hN, fun j hj ↦ hJ hj⟩

/-- A balance point: both halves have the same mass. -/
def IsBalance (ρ : Measure ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ T, 0 < T → mom (negHalf ρ) a 0 T = mom (posHalf ρ) a 0 T

/-- The zero `z` has the index `n`. -/
def HasIndex (ρ : Measure ℝ) (a : ℝ → ℝ) (z : ℝ → ℂ) (n : ℤ) : Prop := ∃ C : ℝ, ∀ᶠ T in atTop,
  ‖z T - (a T + (height n / Balance.halfGap (posHalf ρ) (negHalf ρ) a T : ℝ) * Complex.I)‖ ≤
    C * spread (posHalf ρ) (negHalf ρ) a T

/-- A common index: two continuous zeros with this index, equal weights and equal critical values. -/
def CommonIndex (P R : Measure ℝ) (a b : ℝ → ℝ) (n : ℤ) : Prop := ∃ (z y : ℝ → ℂ) (T₀ : ℝ),
  ContinuousOn z (Ici T₀) ∧ ContinuousOn y (Ici T₀) ∧
  (∀ T, T₀ ≤ T → heat P T (z T) = 0) ∧ (∀ T, T₀ ≤ T → heat R T (y T) = 0) ∧
  HasIndex P a z n ∧ HasIndex R b y n ∧
  ∀ T, T₀ ≤ T → weight P T (z T) = weight R T (y T) ∧ peak P T (z T) = peak R T (y T)

section balance
variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {K : ℝ}
  {a a₀ a' b b₀ b' : ℝ → ℝ}

/-- There is a balance point. -/
theorem exists_isBalance (hP : Ends P K) : ∃ a, IsBalance P a := by
  obtain ⟨a, a', h⟩ := exists_framed hP
  exact ⟨a, h.balance.equal⟩

omit [IsProbabilityMeasure P] in
/-- There is only one balance point. -/
theorem IsBalance.unique [IsFiniteMeasure P] (hP : Ends P K) (h : IsBalance P a) (h₀ : IsBalance P a₀)
    {T : ℝ} (hT : 0 < T) : a T = a₀ T := by
  refine (hP.halves.strictMono_excess T).injective ?_
  have h1 : excess (posHalf P) (negHalf P) (T, a T) = 0 := sub_eq_zero.mpr (h T hT).symm
  have h2 : excess (posHalf P) (negHalf P) (T, a₀ T) = 0 := sub_eq_zero.mpr (h₀ T hT).symm
  exact h1.trans h2.symm

lemma mom_same {μ : Measure ℝ} {T : ℝ} (h : a T = a₀ T) (j : ℕ) : mom μ a j T = mom μ a₀ j T := by
  simp only [mom, psi, h]

omit [IsProbabilityMeasure P] in
lemma near_same {T : ℝ} (h : a T = a₀ T) {z : ℂ} {n : ℤ} {C : ℝ} :
    ‖z - (a T + (height n / Balance.halfGap (posHalf P) (negHalf P) a T : ℝ) * Complex.I)‖ ≤
      C * spread (posHalf P) (negHalf P) a T ↔
    ‖z - (a₀ T + (height n / Balance.halfGap (posHalf P) (negHalf P) a₀ T : ℝ) * Complex.I)‖ ≤
      C * spread (posHalf P) (negHalf P) a₀ T := by
  simp only [Balance.halfGap, spread, var, mean, mom_same h, h]

/-- The index determines the size of the weight. -/
theorem follows_of (hf : Framed P K a₀ a') (ha : IsBalance P a) {z : ℝ → ℂ} {n : ℤ} {T₀ : ℝ}
    (h0 : ∀ T, T₀ ≤ T → heat P T (z T) = 0) (hi : HasIndex P a z n) :
    ∃ C T₁, T₀ ≤ T₁ ∧ Follows P a₀ z n C T₁ := by
  obtain ⟨C₀, hC₀⟩ := hi
  obtain ⟨T₁, h1⟩ := eventually_atTop.mp (hC₀.and (eventually_gt_atTop 0))
  have hz (T : ℝ) (hT : max T₀ T₁ ≤ T) := (near_same (IsBalance.unique hf.ends ha hf.balance.equal
    (h1 T ((le_max_right _ _).trans hT)).2)).mp (h1 T ((le_max_right _ _).trans hT)).1
  have h0' (T : ℝ) (hT : max T₀ T₁ ≤ T) := h0 T ((le_max_left _ _).trans hT)
  obtain ⟨C, T₂, hC, hw⟩ := hf.ends.weight_near hf.balance h0' hz
  have := hf.ends.halves.neZero_right
  have := hf.ends.halves.neZero_left
  have hs (T : ℝ) := hf.balance.spread_nonneg T
  refine ⟨max C₀ C, max (max T₀ T₁) T₂, (le_max_left _ _).trans (le_max_left _ _),
    fun T hT ↦ h0' T ((le_max_left _ _).trans hT), fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · exact (hz T ((le_max_left _ _).trans hT)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs T))
  · obtain ⟨e, he, hw'⟩ := hw T ((le_max_right _ _).trans hT)
    exact ⟨e, he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs T)), hw'⟩

/-- The two notions of a common index agree. -/
theorem commonIndex_iff (hP : Framed P K a₀ a') (hR : Framed R K b₀ b') (ha : IsBalance P a)
    (hb : IsBalance R b) (n : ℤ) : CommonIndex P R a b n ↔ n ∈ indices P R a₀ b₀ := by
  constructor
  · rintro ⟨z, y, T₀, cz, cy, hz, hy, iz, iy, h⟩
    obtain ⟨C₁, T₁, t1, f1⟩ := follows_of hP ha hz iz
    obtain ⟨C₂, T₂, t2, f2⟩ := follows_of hR hb hy iy
    have := hP.ends.halves.neZero_right
    have := hP.ends.halves.neZero_left
    have := hR.ends.halves.neZero_right
    have := hR.ends.halves.neZero_left
    have t3 : T₀ ≤ max T₁ T₂ := t1.trans (le_max_left _ _)
    exact ⟨z, y, max C₁ C₂, max T₁ T₂,
      follows_mono f1 hP.balance.spread_nonneg (le_max_left _ _) (le_max_left _ _),
      follows_mono f2 hR.balance.spread_nonneg (le_max_right _ _) (le_max_right _ _),
      cz.mono (Ici_subset_Ici.mpr t3), cy.mono (Ici_subset_Ici.mpr t3),
      fun T hT ↦ (h T (t3.trans hT)).1, fun T hT ↦ (h T (t3.trans hT)).2⟩
  · rintro ⟨z, y, C, T₁, h⟩
    refine ⟨z, y, T₁, h.cont_left, h.cont_right, h.left.zero, h.right.zero, ⟨C, ?_⟩, ⟨C, ?_⟩,
      fun T hT ↦ ⟨h.weight T hT, h.peak T hT⟩⟩
    · filter_upwards [eventually_ge_atTop T₁, eventually_gt_atTop 0] with T hT h0
      exact (near_same (IsBalance.unique hP.ends ha hP.balance.equal h0)).mpr (h.left.near T hT)
    · filter_upwards [eventually_ge_atTop T₁, eventually_gt_atTop 0] with T hT h0
      exact (near_same (IsBalance.unique hR.ends hb hR.balance.equal h0)).mpr (h.right.near T hT)

/-- **Laws with the same two ends and infinitely many common indices are equal.** -/
theorem coincide (hP : Ends P K) (hR : Ends R K) (ha : IsBalance P a) (hb : IsBalance R b)
    (h : {n | CommonIndex P R a b n}.Infinite) : P = R := by
  obtain ⟨a₀, a', fP⟩ := exists_framed hP
  obtain ⟨b₀, b', fR⟩ := exists_framed hR
  refine Two.coincide P R K a₀ a' b₀ b' fP fR (shared_of_infinite ?_)
  rwa [show indices P R a₀ b₀ = {n | CommonIndex P R a b n} from
    ext fun n ↦ (commonIndex_iff fP fR ha hb n).symm]

/-- **The formula near the balance point**, for complex times and in terms of the law itself. -/
theorem frame_eq (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a') (U r : ℝ) : ∃ C T₁ : ℝ, 0 ≤ C ∧ ∀ T, T₁ ≤ T → ∀ t u : ℂ,
    ‖t‖ ≤ r → ‖u‖ ≤ U → ∃ e : ℂ, ‖e‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
      cheat P (T + t) (a T - Balance.middle (posHalf P) (negHalf P) a T * t + u) =
        2 * mom (posHalf P) a 0 T * Complex.exp (t * ((Balance.halfGap (posHalf P) (negHalf P) a T ^ 2 -
          Balance.middle (posHalf P) (negHalf P) a T ^ 2) / 2 : ℝ) + Balance.middle (posHalf P) (negHalf P) a T * u) *
          (Complex.cosh (Balance.halfGap (posHalf P) (negHalf P) a T * u) + e) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  obtain ⟨C, T₁, hC, hb, h1⟩ := h.frame_near U r
  refine ⟨C, T₁, hC, fun T hT t u ht hu ↦ ?_⟩
  refine ⟨(Balance.frame (posHalf P) (negHalf P) a T t u -
    2 * Complex.cosh (Balance.halfGap (posHalf P) (negHalf P) a T * u)) / 2, ?_, ?_⟩
  · rw [norm_div, Complex.norm_ofNat]
    exact (half_le_self (norm_nonneg _)).trans ((h1 T hT).2.2 t u ht hu)
  · rw [← Two.cheat_halves hP, h.cheat_frame (hb.trans_le hT), add_comm (t * _)]
    ring

/-- The zeros near the balance point are simple, also at complex times. -/
theorem simple_zero (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a') (U : ℝ) :
    ∃ T₁ : ℝ, ∀ T, T₁ ≤ T → ∀ t u : ℂ, ‖t‖ ≤ 1 → ‖u‖ ≤ U →
      cheat P (T + t) (a T - Balance.middle (posHalf P) (negHalf P) a T * t + u) = 0 →
        deriv (cheat P (T + t)) (a T - Balance.middle (posHalf P) (negHalf P) a T * t + u) ≠ 0 := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := h.pos
  obtain ⟨C₁, S₁, hC₁, hS₁, f1⟩ := h.frame_near U 1
  obtain ⟨C₂, S₂, hC₂, -, f2⟩ := h.deriv_frame_near U 1
  have hsm : Tendsto (fun T ↦ (C₁ + C₂ / K) * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.tendsto_spread.const_mul (C₁ + C₂ / K)
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp (hsm.eventually (gt_mem_nhds one_half_pos))
  refine ⟨max (max S₁ S₂) S₃, fun T hT t u ht hu h0 hd ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3⟩ := hT
  obtain ⟨k1, -, g1⟩ := f1 T i1
  have g1 := g1 t u ht hu
  have g2 := (f2 T i2).2.2 t u ht hu
  have g3 := hS₃ T i3
  have hv0 := h.spread_nonneg T
  set p := posHalf P
  set n := negHalf P
  set v := spread p n a T
  set k := Balance.halfGap p n a T
  set d := Balance.middle p n a T
  have hk0 : 0 < k := by linarith
  have hM : ((mom p a 0 T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mom_zero_pos h.abs_right a T).ne'
  set E : ℂ → ℂ := fun u ↦ mom p a 0 T * Complex.exp (d * u + t * ((k ^ 2 - d ^ 2) / 2 : ℝ)) with hE
  have hE0 (u : ℂ) : E u ≠ 0 := mul_ne_zero hM (Complex.exp_ne_zero _)
  have hEd : Differentiable ℂ E := by fun_prop
  have hfd : Differentiable ℂ (Balance.frame p n a T t) :=
    differentiableOn_univ.mp ((h.heat_frame T).joint.space t (mem_univ _))
  have e1 (u : ℂ) : cheat P (T + t) (a T - d * t + u) = E u * Balance.frame p n a T t u := by
    rw [← Two.cheat_halves hP, h.cheat_frame (hS₁.trans_le i1)]
  have hf0 : Balance.frame p n a T t u = 0 :=
    (mul_eq_zero.mp ((e1 u).symm.trans h0)).resolve_left (hE0 u)
  have hf1 : deriv (Balance.frame p n a T t) u = 0 := by
    have h2 : deriv (fun u ↦ cheat P (T + t) (a T - d * t + u)) u = 0 := by
      rw [deriv_comp_const_add]; exact hd
    rw [funext e1, deriv_fun_mul (hEd u) (hfd u), hf0, mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (hE0 u)
  rw [hf0, zero_sub, norm_neg, norm_mul, Complex.norm_ofNat] at g1
  rw [hf1, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hk0.le] at g2
  have c1 : ‖Complex.cosh (k * u)‖ ≤ 1 / 2 := by
    have : 0 ≤ C₂ / K * v := by positivity
    have : 0 ≤ C₁ * v := by positivity
    linarith
  have c2 : ‖Complex.sinh (k * u)‖ ≤ 1 / 2 := by
    have h3 : K * ‖Complex.sinh (k * u)‖ ≤ C₂ * v :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans g2
    have h4 : ‖Complex.sinh (k * u)‖ ≤ C₂ / K * v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]; linarith
    have : 0 ≤ C₁ * v := by positivity
    linarith
  have h5 : (1 : ℝ) ≤ ‖Complex.cosh (k * u)‖ ^ 2 + ‖Complex.sinh (k * u)‖ ^ 2 := by
    have h6 := norm_sub_le (Complex.cosh (k * u) ^ 2) (Complex.sinh (k * u) ^ 2)
    rwa [Complex.cosh_sq_sub_sinh_sq, norm_one, norm_pow, norm_pow] at h6
  nlinarith [norm_nonneg (Complex.cosh (k * u)), norm_nonneg (Complex.sinh (k * u))]

/-- **A zero with an index**, extended to complex times: its place, its simplicity and its weight. -/
theorem zero_eq (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a') {z : ℝ → ℂ} {n : ℤ}
    {T₀ : ℝ} (h0 : ∀ T, T₀ ≤ T → heat P T (z T) = 0) (hi : HasIndex P a z n) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ ∀ T, T₁ ≤ T →
      (∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball 0 1) ∧
        (∀ t ∈ ball (0 : ℂ) 1, ‖ω t‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
          cheat P (T + t) (Two.line P a n T t + ω t) = 0 ∧
          deriv (cheat P (T + t)) (Two.line P a n T t + ω t) ≠ 0) ∧
        ∀ t : ℝ, |t| < 1 → Two.line P a n T t + ω t = z (T + t)) ∧
      ∃ e : ℂ, ‖e‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
        weight P T (z T) = Balance.bigB (posHalf P) (negHalf P) a T *
          (Balance.phase (posHalf P) (negHalf P) a n T + e) := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := h.pos
  obtain ⟨C₀, hC₀⟩ := hi
  obtain ⟨S₀, h1⟩ := eventually_atTop.mp hC₀
  have hz (T : ℝ) (hT : max T₀ S₀ ≤ T) := h1 T ((le_max_right _ _).trans hT)
  have h0' (T : ℝ) (hT : max T₀ S₀ ≤ T) := h0 T ((le_max_left _ _).trans hT)
  obtain ⟨C₁, S₁, hC₁, hw⟩ := hP.weight_near h h0' hz
  have hs (T : ℝ) := h.spread_nonneg T
  have hF : Follows P a z n (max C₀ C₁) (max (max T₀ S₀) S₁) :=
    ⟨fun T hT ↦ h0' T ((le_max_left _ _).trans hT),
      fun T hT ↦ (hz T ((le_max_left _ _).trans hT)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs T)),
      fun T hT ↦ (hw T ((le_max_right _ _).trans hT)).imp fun e he ↦
        ⟨he.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs T)), he.2⟩⟩
  obtain ⟨C₂, S₂, hC₂, -, h2⟩ := Two.local_zero hP h hF
  obtain ⟨S₃, h3⟩ := simple_zero hP h (2 * |height n| / K + 1)
  obtain ⟨S₄, h4⟩ := eventually_atTop.mp ((show Tendsto (fun T ↦ C₂ * spread (posHalf P) (negHalf P) a T)
    atTop (𝓝 0) by simpa using h.tendsto_spread.const_mul C₂).eventually (gt_mem_nhds one_pos))
  obtain ⟨_, S₅, -, -, h5⟩ := h.frame_near 0 0
  refine ⟨max C₁ C₂, max (max S₁ S₂) (max S₃ (max S₄ S₅)), hC₁.trans (le_max_left _ _), fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨i1, i2⟩, i3, i4, i5⟩ := hT
  refine ⟨?_, (hw T i1).imp fun e he ↦
    ⟨he.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs T)), he.2⟩⟩
  obtain ⟨ω, w1, w2, w3⟩ := h2 T i2
  refine ⟨ω, w1, fun t ht ↦ ⟨(w2 t ht).1.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs T)), (w2 t ht).2.2, ?_⟩, w3⟩
  have hk := (h5 T i5).1
  have hk0 : 0 < Balance.halfGap (posHalf P) (negHalf P) a T := by linarith
  have hu : ‖((height n / Balance.halfGap (posHalf P) (negHalf P) a T : ℝ) : ℂ) * Complex.I + ω t‖ ≤
      2 * |height n| / K + 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((w2 t ht).1.trans (h4 T i4).le))
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hk0, div_le_div_iff₀ hk0 hK]
    nlinarith [abs_nonneg (height n)]
  have h6 := h3 T i3 t _ (mem_ball_zero_iff.mp ht).le hu
  have h7 : Two.line P a n T t + ω t = a T - Balance.middle (posHalf P) (negHalf P) a T * t +
      (((height n / Balance.halfGap (posHalf P) (negHalf P) a T : ℝ) : ℂ) * Complex.I + ω t) := by
    rw [Two.line, add_assoc]
  rw [h7]
  exact h6 (h7 ▸ (w2 t ht).2.2)

end balance

section formulas
variable {μ : Measure ℝ} {K : ℝ}

/-- The derivative of the transform of a density. -/
theorem hasDerivAt_tr {f : ℝ → ℝ} (h : Two.Dens μ f K) (T : ℝ) (z : ℂ) :
    HasDerivAt (Two.tr μ f T) (Two.tr μ (Two.pw 1 f) T z) z := by
  have hd := h.pw 1
  set M := max |T| (‖z‖ + 1) with hM
  have hM0 : 0 ≤ M := (abs_nonneg T).trans (le_max_left _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
    (F := fun (w : ℂ) (x : ℝ) ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + w * x) * f x)
    (F' := fun (w : ℂ) (x : ℝ) ↦ Complex.exp ((T * (x ^ 2 / 2) : ℝ) + w * x) * (Two.pw 1 f x : ℝ))
    (bound := fun x ↦ Real.exp (M * (K ^ 2 / 2) + M * K) * |Two.pw 1 f x|)
    (ball_mem_nhds z one_pos) (Eventually.of_forall fun w ↦ h.meas T w) (h.integrable T z)
    (hd.meas T z) ?_ (hd.int.abs.const_mul _) ?_).2
  · filter_upwards [hd.out] with x hx w hw
    have hw' : ‖w‖ ≤ M := by
      have h1 := norm_sub_norm_le w z
      have h2 := mem_ball_iff_norm.mp hw
      exact (by linarith : ‖w‖ ≤ ‖z‖ + 1).trans (le_max_right _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases h1 : K < |x|
    · simp [hx h1]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [Two.norm_kernel]
    have h3 := not_lt.mp h1
    refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
    · have h2 : x ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h3 2
      calc T * (x ^ 2 / 2) ≤ |T| * (x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self T) (by positivity)
        _ ≤ M * (K ^ 2 / 2) := by
            have : |T| ≤ M := le_max_left _ _
            gcongr
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((Complex.abs_re_le_norm w).trans hw') h3 (abs_nonneg _) hM0
  · refine Eventually.of_forall fun x w _ ↦ ?_
    have h1 := (((hasDerivAt_id w).mul_const (x : ℂ)).const_add ((T * (x ^ 2 / 2) : ℝ) : ℂ)).cexp.mul_const (f x : ℂ)
    refine h1.congr_deriv ?_
    simp only [Two.pw, id_eq]
    push_cast
    ring

/-- **The difference of two transforms**, with the derivative in `z`. -/
theorem heat_diff {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] (hK : 0 ≤ K)
    (hP : ∀ᵐ x ∂P, |x| ≤ K) (hR : ∀ᵐ x ∂R, |x| ≤ K) (T : ℝ) (z : ℂ) :
    heat P T z - heat R T z =
      T * deriv (Two.tr volume (Two.tails P R) T) z + z * Two.tr volume (Two.tails P R) T z := by
  rw [(hasDerivAt_tr (Two.tails_dens hK hP hR) T z).deriv]
  exact Two.heat_sub hK hP hR T z

/-- The relative entropy of a tilted law is the expression `entropy`. -/
theorem relative_entropy [IsProbabilityMeasure μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) (α : ℝ → ℝ) (t : ℝ) :
    ∫ x, llr (μ.tilted (psi α t)) μ x ∂(μ.tilted (psi α t)) = entropy μ α t := by
  have hi : Integrable (fun x ↦ Real.exp (psi α t x)) μ := by
    simpa only [pow_zero, one_mul] using integrable_weight hK α 0 t
  have e0 : ∫ x, Real.exp (psi α t x) ∂μ = mom μ α 0 t := by simp only [mom, pow_zero, one_mul]
  have hp := (mom_zero_pos hK α t).ne'
  change ∫ x, Real.log ((μ.tilted (psi α t)).rnDeriv μ x).toReal ∂(μ.tilted (psi α t)) = _
  rw [integral_congr_ae ((tilted_absolutelyContinuous μ (psi α t)).ae_eq
    (log_rnDeriv_tilted_left_self hi)), integral_tilted, e0]
  have e1 (x : ℝ) : (Real.exp (psi α t x) / mom μ α 0 t) • (psi α t x - Real.log (mom μ α 0 t)) =
      (t / 2 / mom μ α 0 t) * (x ^ 2 * Real.exp (psi α t x)) +
        (α t / mom μ α 0 t) * (x ^ 1 * Real.exp (psi α t x)) -
        (Real.log (mom μ α 0 t) / mom μ α 0 t) * (x ^ 0 * Real.exp (psi α t x)) := by
    rw [smul_eq_mul, show psi α t x = t * (x ^ 2 / 2) + α t * x from rfl]; ring
  simp_rw [e1]
  have i2 := (integrable_weight hK α 2 t).const_mul (t / 2 / mom μ α 0 t)
  have i1 := (integrable_weight hK α 1 t).const_mul (α t / mom μ α 0 t)
  have i0 := (integrable_weight hK α 0 t).const_mul (Real.log (mom μ α 0 t) / mom μ α 0 t)
  have i3 : Integrable (fun x ↦ t / 2 / mom μ α 0 t * (x ^ 2 * Real.exp (psi α t x)) +
      α t / mom μ α 0 t * (x ^ 1 * Real.exp (psi α t x))) μ := i2.add i1
  rw [integral_sub i3 i0, integral_add i2 i1, integral_const_mul, integral_const_mul,
    integral_const_mul]
  change t / 2 / mom μ α 0 t * mom μ α 2 t + α t / mom μ α 0 t * mom μ α 1 t -
    Real.log (mom μ α 0 t) / mom μ α 0 t * mom μ α 0 t = _
  rw [entropy, div_mul_cancel₀ _ hp]
  ring

/-- **The bound for the relative entropy**, in terms of later variances. -/
theorem relative_entropy_le [IsProbabilityMeasure μ] (hK : ∀ᵐ x ∂μ, |x| ≤ K) {α α' : ℝ → ℝ} {b : ℝ}
    (hb : b < 0) (hα : ∀ t, b < t → HasDerivAt α (α' t) t) (hα' : ContinuousOn α' (Ioi b))
    {A l : ℝ} (hl : 0 ≤ l) (hA : ∀ t ∈ Icc 0 l, |α' t| ≤ A) (h0 : α 0 = 0) :
    ∫ x, llr (μ.tilted (psi α l)) μ x ∂(μ.tilted (psi α l)) ≤
      (K + A) ^ 2 * ∫ t in (0 : ℝ)..l, t * var μ α t := by
  have h1 := entropy_le hK hb hα hα' hl hA h0
  have h2 : entropy μ α 0 = 0 := by
    have : mom μ α 0 0 = 1 := by simp [mom, psi, h0]
    rw [entropy, this, h0]; simp
  rwa [h2, sub_zero, ← relative_entropy hK] at h1

end formulas

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K L : ℝ}

/-- The second case: the same two ends and infinitely many common indices, for suitable
orientations. -/
def Joined (μ ν : Measure ℝ) : Prop := ∃ (K : ℝ) (σ τ : Bool),
  Ends (side μ σ) K ∧ Ends (side ν τ) K ∧ ∀ a b, IsBalance (side μ σ) a → IsBalance (side ν τ) b →
    {n | CommonIndex (side μ σ) (side ν τ) a b n}.Infinite

theorem ends_matching {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : Ends μ K)
    (hν : Ends ν L) (ha : Agreement μ ν l) : (μ = ν ∨ μ = mirror ν) ∨ Joined μ ν := by
  have hμc := ends_compact hμ
  have hνc := ends_compact hν
  obtain ⟨a,a',hfμ⟩ := exists_framed hμ
  obtain ⟨b,b',hfν⟩ := exists_framed hν
  by_cases h1 : ∀ w, w ≠ 0 → ord μ w = ord (mirror μ) w
  · have e1 := even_of_balanced hμ h1
    by_cases h2 : ∀ w, w ≠ 0 → ord ν w = ord (mirror ν) w
    · exact Or.inl (Or.inl (even_even e1 (even_of_balanced hν h2) hl ha hμ hν))
    · push_neg at h2
      obtain ⟨w,hw,hne⟩ := h2
      obtain ⟨c,hc⟩ := exists_single hne
      exact (even_absurd e1 hl ha ha.symm hfμ hfν hw hc).elim
  push_neg at h1
  obtain ⟨w₁,hw₁,hne₁⟩ := h1
  obtain ⟨c₁,hc₁⟩ := exists_single hne₁
  by_cases h2 : ∀ w, w ≠ 0 → ord ν w = ord (mirror ν) w
  · exact (even_absurd (even_of_balanced hν h2) hl ha.symm ha hfν hfμ hw₁ hc₁).elim
  push_neg at h2
  obtain ⟨w₂,hw₂,hne₂⟩ := h2
  obtain ⟨c₂,hc₂⟩ := exists_single hne₂
  obtain ⟨x,hx,hy⟩ := exists_times hfμ hfν
  have hcount : Counted μ ν := ⟨hμc,hνc,
    (same_count hμc hνc hl ha ha.symm hfμ hfν hx hy hw₁ hw₂ hc₁ hc₂).2⟩
  have hK : K = L := (same_width hμc hνc hl ha hfμ hfν hx hy hw₁
    (by rw [hc₁]; exact one_ne_zero)).2
  by_cases hfin : {w | w ≠ 0 ∧ ord μ w ≠ ord (mirror μ) w}.Finite
  · obtain ⟨w₀,hw₀⟩ : ∃ w₀, M μ w₀ = 0 := by
      by_contra! hcon
      have h3 (w : ℂ) : ord μ w = 0 := by
        rw [ord, analyticOrderNatAt, (M_entire hμc w).analyticOrderAt_eq_zero.mpr (hcon w)]
        rfl
      rw [ord_mirror, h3, h3] at hne₁
      exact hne₁ rfl
    rcases hcount.finite hl ha hfin hw₀ with h3 | h3
    · exact Or.inl (Or.inl (ends_centered hμ hν h3.centered_eq).1)
    · exact Or.inl (Or.inr (ends_centered hμ (ends_mirror hν) h3.centered_eq).1)
  · obtain ⟨σ,τ,V,c,hV,hS⟩ := hcount.infinite hl ha hfin
    have hside {κ : Measure ℝ} (hκ : Ends κ K) (σ : Bool) : Ends (side κ σ) K := by
      cases σ
      · exact ends_mirror hκ
      · exact hκ
    subst hK
    obtain ⟨p,p',hp⟩ := exists_framed (hside hμ σ)
    obtain ⟨q,q',hq⟩ := exists_framed (hside hν τ)
    refine Or.inr ⟨K, σ, τ, hp.ends, hq.ends, fun a₁ b₁ ha₁ hb₁ ↦ ?_⟩
    rw [show {n | CommonIndex (side μ σ) (side ν τ) a₁ b₁ n} = indices (side μ σ) (side ν τ) p q from
      ext fun n ↦ commonIndex_iff hp hq ha₁ hb₁ n]
    exact infinite_of_shared (hS.common hV hp hq)

/-- **The matching of the indices.** Two compact laws whose errors agree to infinite order are
congruent, or they have opposite ends and infinitely many common indices after shifts and
reflections. -/
theorem matching {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hμ : IsCompact μ.support)
    (hν : IsCompact ν.support) (ha : Agreement μ ν l) :
    Congruent μ ν ∨ ∃ s t : ℝ, Joined (centered μ s) (centered ν t) := by
  rcases normal_form hμ with ⟨x,rfl⟩ | ⟨s,K,h1⟩
  · rcases normal_form hν with ⟨y,rfl⟩ | ⟨t,L,h2⟩
    · refine Or.inl ⟨x-y,Or.inl ?_⟩
      rw [centered, Measure.map_dirac' (by fun_prop), sub_sub_cancel]
    · refine (ends_dirac hl h2 x ?_).elim
      have := centered_agreement hν hμ ha.symm t 0
      rwa [centered_zero] at this
  · rcases normal_form hν with ⟨y,rfl⟩ | ⟨t,L,h2⟩
    · refine (ends_dirac hl h1 y ?_).elim
      have := centered_agreement hμ hν ha s 0
      rwa [centered_zero] at this
    · rcases ends_matching hl h1 h2 (centered_agreement hμ hν ha s t) with h | h
      · exact Or.inl (congruent_of h)
      · exact Or.inr ⟨s,t,h⟩

end MMSE.Article

#print axioms MMSE.Article.matching
#print axioms MMSE.Article.coincide
