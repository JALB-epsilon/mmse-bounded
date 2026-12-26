import Two.Slow
import Two.Slower

/-! The components of a flow with a winning mode, when the coefficients are of the size of a slowly
varying function. -/

noncomputable section
open MeasureTheory Real Set Filter Topology

namespace MMSE.Two

/-- A slowly varying function that tends to zero. -/
structure Slow (v : ℝ → ℝ) : Prop where
  pos : ∀ᶠ T in atTop, 0 < v T
  lim : Tendsto v atTop (𝓝 0)
  slow : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, HasDerivAt v (deriv v T) T ∧ |deriv v T| ≤ ε * v T

/-- Exponentially small terms are small compared with a slowly varying function. -/
theorem Slow.exp {v : ℝ → ℝ} (h : Slow v) {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, Real.exp (-(c * T)) ≤ η * v T := by
  obtain ⟨T₀, h0⟩ := eventually_atTop.mp (h.pos.and (h.slow (c / 2) (half_pos hc)))
  have hd (T : ℝ) (hT : T₀ ≤ T) : HasDerivAt (fun T ↦ Real.exp (c / 2 * T) * v T)
      (Real.exp (c / 2 * T) * (c / 2 * v T + deriv v T)) T := by
    have h1 : HasDerivAt (fun T : ℝ ↦ c / 2 * T) (c / 2) T := by
      simpa using (hasDerivAt_id T).const_mul (c / 2)
    refine (h1.exp.mul (h0 T hT).2.1).congr_deriv ?_
    ring
  have mono : MonotoneOn (fun T ↦ Real.exp (c / 2 * T) * v T) (Ici T₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
      (fun T hT ↦ (hd T hT).continuousAt.continuousWithinAt)
      (fun T hT ↦ (hd T (interior_subset hT)).hasDerivWithinAt) fun T hT ↦ by
        have h1 := (abs_le.mp (h0 T (interior_subset hT)).2.2).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
  set c₀ := Real.exp (c / 2 * T₀) * v T₀ with hc₀
  have hc₀0 : 0 < c₀ := mul_pos (Real.exp_pos _) (h0 T₀ le_rfl).1
  have lim : Tendsto (fun T ↦ Real.exp (-(c / 2 * T))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (half_pos hc)))
  filter_upwards [eventually_ge_atTop T₀, lim.eventually (gt_mem_nhds (mul_pos hη hc₀0))] with T hT h1
  have h2 : c₀ ≤ Real.exp (c / 2 * T) * v T := mono self_mem_Ici hT hT
  have h3 := Real.exp_pos (-(c / 2 * T))
  have e1 : Real.exp (-(c * T)) = Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(c / 2 * T)) * Real.exp (c / 2 * T) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [e1]
  calc _ ≤ η * c₀ * Real.exp (-(c / 2 * T)) := mul_le_mul_of_nonneg_right h1.le h3.le
    _ ≤ η * (Real.exp (c / 2 * T) * v T) * Real.exp (-(c / 2 * T)) := by gcongr
    _ = η * v T * (Real.exp (-(c / 2 * T)) * Real.exp (c / 2 * T)) := by ring
    _ = _ := by rw [e2, mul_one]

theorem freq_gap {j k : ℕ} (hj : 1 ≤ j) (h : j < k) :
    (freq k + 1) * |(k : ℝ) - j| ≤ freq k ^ 2 - freq j ^ 2 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
  have hπ := Real.pi_gt_three
  rw [abs_of_pos (by linarith), freq, freq]
  have h1 : (k : ℝ) - j ≤ k * π / 2 - j * π / 2 := by nlinarith
  have h2 : k * π / 2 + 1 ≤ k * π / 2 + j * π / 2 := by nlinarith
  have h3 : 0 ≤ k * π / 2 + 1 := by positivity
  calc _ ≤ (k * π / 2 + j * π / 2) * (k * π / 2 - j * π / 2) :=
        mul_le_mul h2 h1 (by linarith) (by linarith)
    _ = _ := by ring

theorem freq_gap' {j k : ℕ} (h : k < j) :
    (freq k + 1) * |(k : ℝ) - j| ≤ freq j ^ 2 - freq k ^ 2 := by
  have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hπ := Real.pi_gt_three
  rw [abs_sub_comm, abs_of_pos (by linarith), freq, freq]
  have h1 : (j : ℝ) - k ≤ j * π / 2 - k * π / 2 := by nlinarith
  have h2 : k * π / 2 + 1 ≤ j * π / 2 + k * π / 2 := by nlinarith
  have h3 : 0 ≤ k * π / 2 + 1 := by positivity
  calc _ ≤ (j * π / 2 + k * π / 2) * (j * π / 2 - k * π / 2) :=
        mul_le_mul h2 h1 (by linarith) (by linarith)
    _ = _ := by ring

theorem one_le_dist {j k : ℕ} (h : k ≠ j) : 1 ≤ |(k : ℝ) - j| := by
  have h1 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast h))
  exact_mod_cast h1

/-- **Many scalar equations with a slowly varying force.** -/
theorem comp_bound {κ Γ v : ℝ → ℝ} {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hv : Slow v)
    (hΓ : ∀ᶠ T in atTop, HasDerivAt Γ (κ T) T ∧ κ₀ ≤ κ T) {j : ℕ} (hj : 1 ≤ j)
    {x f : ℕ → ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (h : ∀ᶠ T in atTop, ∀ k, k ≠ j →
      HasDerivAt (x k) (κ T * (freq k ^ 2 - freq j ^ 2) * x k T + f k T) T ∧
        |f k T| ≤ β * (freq k + 1) * v T ∧ |x k T| ≤ 2) :
    ∀ᶠ T in atTop, ∀ k, k ≠ j → |x k T| ≤ 4 * β / κ₀ * (v T / |(k : ℝ) - j|) := by
  obtain ⟨T₀, h0⟩ := eventually_atTop.mp (((h.and hΓ).and (hv.pos.and
    (hv.slow (κ₀ / 2) (half_pos hκ₀)))).and (hv.lim.eventually (gt_mem_nhds one_pos)))
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hη : 0 < β / (κ₀ * j * (2 * Real.exp (κ₀ * T₀))) := by positivity
  filter_upwards [eventually_ge_atTop T₀, hv.exp hκ₀ hη] with T hT hexp k hk
  have hvT := (h0 T hT).1.2.1
  have hd := one_le_dist hk
  set d := |(k : ℝ) - j| with hdd
  have hd0 : 0 < d := by linarith
  have hf0 := freq_nonneg k
  set A := β * (freq k + 1) with hA
  have hA0 : 0 < A := by positivity
  -- the force
  have hδ (T : ℝ) (hT : T₀ ≤ T) : HasDerivAt (fun T ↦ A * v T) (A * deriv v T) T ∧
      |A * deriv v T| ≤ κ₀ / 2 * (A * v T) := by
    obtain ⟨h1, h2⟩ := (h0 T hT).1.2.2
    refine ⟨h1.const_mul A, ?_⟩
    rw [abs_mul, abs_of_pos hA0]
    calc _ ≤ A * (κ₀ / 2 * v T) := mul_le_mul_of_nonneg_left h2 hA0.le
      _ = _ := by ring
  -- the common estimate of the quotient
  have quot {G : ℝ} (hG : (freq k + 1) * d ≤ G) :
      κ₀ / 2 < κ₀ * G ∧ 0 ≤ G ∧ A * v T / (κ₀ * G - κ₀ / 2) ≤ 2 * β / κ₀ * (v T / d) := by
    have h1 : 1 ≤ (freq k + 1) * d := by nlinarith
    have h2 : κ₀ * ((freq k + 1) * d) / 2 ≤ κ₀ * G - κ₀ / 2 := by nlinarith
    have h3 : 0 < κ₀ * ((freq k + 1) * d) / 2 := by positivity
    refine ⟨by nlinarith, by linarith, ?_⟩
    refine (div_le_div_of_nonneg_left (by positivity) h3 h2).trans (le_of_eq ?_)
    rw [hA]; field_simp
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · obtain ⟨q1, q2, q3⟩ := quot (freq_gap' hlt)
    set G := freq j ^ 2 - freq k ^ 2 with hG
    have h1 := stable (x := x k) (γ := fun T ↦ κ T * G) (f := f k) (δ := fun T ↦ A * v T)
      (Γ := fun T ↦ Γ T * G) (γ₀ := κ₀ * G) q1
      (fun T hT ↦ ((h0 T hT).1.1.1 k hk).1.congr_deriv (by rw [hG]; ring))
      (fun T hT ↦ (h0 T hT).1.1.2.1.mul_const G)
      (fun T hT ↦ mul_le_mul_of_nonneg_right (h0 T hT).1.1.2.2 q2)
      (fun T hT ↦ ((h0 T hT).1.1.1 k hk).2.1) hδ T hT
    have h2 : |x k T₀| * Real.exp (-(κ₀ * G * (T - T₀))) ≤ β / κ₀ * (v T / d) := by
      have h3 := ((h0 T₀ le_rfl).1.1.1 k hk).2.2
      have hG1 : 1 ≤ G := by
        have := freq_gap' hlt
        rw [← hG, ← hdd] at this
        nlinarith
      have h4 : Real.exp (-(κ₀ * G * (T - T₀))) ≤ Real.exp (κ₀ * T₀) * Real.exp (-(κ₀ * T)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : κ₀ * 1 * (T - T₀) ≤ κ₀ * G * (T - T₀) := by
          have : 0 ≤ T - T₀ := sub_nonneg.mpr hT
          gcongr
        linarith
      have hdj : d ≤ j := by
        have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [hdd, abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      have hE := Real.exp_pos (κ₀ * T₀)
      calc _ ≤ 2 * (Real.exp (κ₀ * T₀) * Real.exp (-(κ₀ * T))) :=
            mul_le_mul h3 h4 (Real.exp_pos _).le zero_le_two
        _ ≤ 2 * (Real.exp (κ₀ * T₀) * (β / (κ₀ * j * (2 * Real.exp (κ₀ * T₀))) * v T)) := by gcongr
        _ = β / κ₀ * (v T / j) := by field_simp
        _ ≤ _ := by gcongr
    have e : 4 * β / κ₀ * (v T / d) = 2 * β / κ₀ * (v T / d) + β / κ₀ * (v T / d) +
        β / κ₀ * (v T / d) := by ring
    have h5 : 0 ≤ β / κ₀ * (v T / d) := by positivity
    linarith
  · have hG0 : (freq k + 1) * d ≤ freq k ^ 2 - freq j ^ 2 := freq_gap hj hgt
    obtain ⟨q1, q2, q3⟩ := quot hG0
    set G := freq k ^ 2 - freq j ^ 2 with hG
    have h1 := unstable (x := x k) (γ := fun T ↦ κ T * G) (f := f k) (δ := fun T ↦ A * v T)
      (Γ := fun T ↦ Γ T * G) (γ₀ := κ₀ * G) (M := 2 + A) (half_pos hκ₀).le q1
      (fun T hT ↦ ((h0 T hT).1.1.1 k hk).1)
      (fun T hT ↦ (h0 T hT).1.1.2.1.mul_const G)
      (fun T hT ↦ mul_le_mul_of_nonneg_right (h0 T hT).1.1.2.2 q2)
      (fun T hT ↦ ((h0 T hT).1.1.1 k hk).2.1) hδ
      (fun T hT ↦ ⟨((h0 T hT).1.1.1 k hk).2.2.trans (by linarith), by
        have h2 := mul_le_mul_of_nonneg_left (h0 T hT).2.le hA0.le
        linarith⟩) T hT
    have e : 4 * β / κ₀ * (v T / d) = 2 * (2 * β / κ₀ * (v T / d)) := by ring
    have h5 : 0 ≤ 2 * β / κ₀ * (v T / d) := by positivity
    linarith

end MMSE.Two
