import Bounded.Gain
import Mathlib.Analysis.Complex.AbsMax

/-! A common set of heights for all small scales.

A bounded holomorphic function on a strip that is not small at one interior point
can be very small on discs near the edge only for a short set of heights. The proof
applies the maximum principle to the function times explicit factors with poles in
the discs. -/

noncomputable section
open MeasureTheory Set Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

variable {ι : Type*} {g : ℂ → ℂ} {X B M : ℝ}

/-- The center of the disc at height `y` and scale `r`. -/
def diskCenter (B r y : ℝ) : ℂ := ⟨B * r, y⟩

/-- Total size of the scales of separated discs on which `g` is small. -/
theorem sum_scales_le (hX : 0 < X) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hg : DifferentiableOn ℂ g {z | 0 < z.re ∧ z.re < X})
    (hup : ∀ z : ℂ, 0 < z.re → z.re < X → ‖g z‖ ≤ exp M)
    (hlow : exp (-M) ≤ ‖g ((X / 2 : ℝ) : ℂ)‖) (s : Finset ι) {y r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hrX : ∀ i ∈ s, B * r i ≤ X / 20) (hy : ∀ i ∈ s, |y i| ≤ X / 20)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j < |y i - y j|) {n : ℕ} {L : ℝ}
    (hL : n * (168 * B ^ 2) ≤ L)
    (hsmall : ∀ i ∈ s, ∀ z, dist z (diskCenter B (r i) (y i)) = r i / 8 → ‖g z‖ ≤ exp (-L)) :
    n * ∑ i ∈ s, B * r i ≤ 3 / 2 * M * X := by
  classical
  let p : ι → ℂ := fun i ↦ diskCenter B (r i) (y i)
  have hpr (i : ι) : (p i).re = B * r i := rfl
  have hpi (i : ι) : (p i).im = y i := rfl
  set τ := ∑ i ∈ s, B * r i with hτ
  have hb (i : ι) (hi : i ∈ s) : 0 < B * r i := mul_pos (by linarith) (hr i hi)
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun i hi ↦ (hb i hi).le
  set β := 5 / 2 * τ / X ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  let F : ℂ → ℂ := fun z ↦
    g z * (∏ i ∈ s, mirror (p i) z) ^ n * Complex.exp (((-(n * β) : ℝ) : ℂ) * z)
  -- size of the comparison function
  have hF {z : ℂ} {c d : ℝ} (hz : ∀ i ∈ s, z ≠ p i) (hc : ‖g z‖ ≤ exp c)
      (hd : ∑ i ∈ s, gain (p i) z ≤ d) (h : c + n * d - n * β * z.re ≤ M + 1) :
      ‖F z‖ ≤ exp (M + 1) := by
    have h1 : ∏ i ∈ s, ‖mirror (p i) z‖ ≤ exp d := by
      calc _ ≤ ∏ i ∈ s, exp (gain (p i) z) :=
            Finset.prod_le_prod (fun i _ ↦ norm_nonneg _) fun i hi ↦ norm_mirror_le (hz i hi)
        _ = exp (∑ i ∈ s, gain (p i) z) := (exp_sum _ _).symm
        _ ≤ _ := exp_le_exp.mpr hd
    have h2 : (∏ i ∈ s, ‖mirror (p i) z‖) ^ n ≤ exp (n * d) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) h1 n
    calc ‖F z‖ = ‖g z‖ * (∏ i ∈ s, ‖mirror (p i) z‖) ^ n * exp (-(n * β) * z.re) := by
          simp only [F, norm_mul, norm_pow, norm_prod, Complex.norm_exp, Complex.re_ofReal_mul]
      _ ≤ exp c * exp (n * d) * exp (-(n * β) * z.re) := by gcongr
      _ = exp (c + n * d - n * β * z.re) := by rw [← exp_add, ← exp_add]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr h
  -- the distance from the left edge
  obtain ⟨δ, hδ0, hδX, hδb, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < X / 2 ∧ (∀ i ∈ s, δ ≤ B * r i / 2) ∧
      n * ∑ i ∈ s, 8 * δ / (B * r i) ≤ 1 := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ s, δ ≤ B * r i / 2 :=
      (Finset.eventually_all s).mpr fun i hi ↦ by
        filter_upwards [Ioo_mem_nhdsGT (half_pos (hb i hi))] with δ hδ using hδ.2.le
    have h2 : Tendsto (fun δ : ℝ ↦ n * ∑ i ∈ s, 8 * δ / (B * r i)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ ↦ (n : ℝ) * ∑ i ∈ s, 8 * δ / (B * r i) := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, zero_div, Finset.sum_const_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h3, h4, h5⟩ := (h1.and ((h2.eventually (ge_mem_nhds one_pos)).and
      (Ioo_mem_nhdsGT (half_pos hX)))).exists
    exact ⟨δ, h5.1, h5.2, h3, h4⟩
  -- the height of the rectangle
  set w := 1 + 2 * X * (n * τ) with hw
  have hw1 : 1 ≤ w := by have : 0 ≤ 2 * X * (n * τ) := by positivity
                         linarith
  let U : Set ℂ := {z | δ < z.re ∧ z.re < 19 / 20 * X ∧ |z.im| < X / 20 + w ∧
    ∀ i ∈ s, r i / 8 < dist z (p i)}
  let V : Set ℂ := {z | δ ≤ z.re ∧ z.re ≤ 19 / 20 * X ∧ |z.im| ≤ X / 20 + w ∧
    ∀ i ∈ s, r i / 8 ≤ dist z (p i)}
  have hUV : closure U ⊆ V := by
    refine closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le,
      fun i hi ↦ (hz.2.2.2 i hi).le⟩) ?_
    simp only [V, setOf_and, setOf_forall]
    refine (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le Complex.continuous_im.abs continuous_const).inter ?_))
    exact isClosed_biInter fun i _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hUo : IsOpen U := by
    have e : U = {z : ℂ | δ < z.re} ∩ ({z : ℂ | z.re < 19 / 20 * X} ∩
        ({z : ℂ | |z.im| < X / 20 + w} ∩ ⋂ i ∈ s, {z : ℂ | r i / 8 < dist z (p i)})) := by
      ext z; simp [U]
    rw [e]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
          (isOpen_biInter_finset fun i _ ↦
            isOpen_lt continuous_const (continuous_id.dist continuous_const))))
  have hUb : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := X + (X / 20 + w))).subset
      fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ hz.2.2.1.le)
    rw [abs_of_pos (hδ0.trans hz.1)]
    linarith [hz.2.1]
  have hne {z : ℂ} (hz : z ∈ V) (i : ι) (hi : i ∈ s) : z ≠ p i := fun h ↦ by
    have := hz.2.2.2 i hi
    rw [h, dist_self] at this
    linarith [hr i hi]
  have hdiff : DiffContOnCl ℂ F U := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_
    have hzV := hUV hz
    have hgz : DifferentiableAt ℂ g z := (hg z ⟨hδ0.trans_le hzV.1, by linarith [hzV.2.1]⟩
      ).differentiableAt (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
          ⟨hδ0.trans_le hzV.1, by simp only [mem_setOf_eq]; linarith [hzV.2.1]⟩)
    have hm : DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, mirror (p i) z) z := by
      refine DifferentiableAt.fun_finset_prod fun i hi ↦ ?_
      exact (differentiableAt_id.add_const _).div (differentiableAt_id.sub_const _)
        (sub_ne_zero.mpr (hne hzV i hi))
    exact (hgz.mul (hm.pow n)).mul (((differentiableAt_id).const_mul _).cexp)
  -- the bound on the boundary
  have hbd : ∀ z ∈ frontier U, ‖F z‖ ≤ exp (M + 1) := by
    intro z hz
    rw [hUo.frontier_eq] at hz
    have hzV := hUV hz.1
    have hz0 : 0 < z.re := hδ0.trans_le hzV.1
    have hzX : z.re < X := by linarith [hzV.2.1]
    have hdrift : 0 ≤ n * β * z.re := by positivity
    by_cases h1 : z.re = δ
    · exact hF (hne hzV) (hup z hz0 hzX) (d := ∑ i ∈ s, 8 * δ / (B * r i))
        (Finset.sum_le_sum fun i hi ↦ gain_left (hb i hi) hδ0 (hδb i hi) h1) (by linarith)
    by_cases h2 : z.re = 19 / 20 * X
    · refine hF (hne hzV) (hup z hz0 hzX) (d := 19 / 8 * τ / X) ?_ (le_of_eq_of_le (b := M) ?_
        (by linarith))
      · rw [hτ, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_le_sum fun i hi ↦ gain_right hX (hb i hi) (hrX i hi) h2
      · rw [h2, hβ]; field_simp; ring
    by_cases h3 : |z.im| = X / 20 + w
    · refine hF (hne hzV) (hup z hz0 hzX) (d := 2 * X * τ / w ^ 2) ?_ ?_
      · rw [hτ, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi ↦ gain_far (hb i hi) hz0 hzX.le (by linarith) ?_
        have := abs_sub_abs_le_abs_sub z.im (y i)
        rw [hpi]
        linarith [hy i hi]
      · have h6 : n * (2 * X * τ / w ^ 2) ≤ 1 := by
          rw [← mul_div_assoc, div_le_one (by positivity)]
          nlinarith
        linarith
    -- the remaining part lies on one of the circles
    obtain ⟨k, hk, hkz⟩ : ∃ k ∈ s, dist z (p k) = r k / 8 := by
      by_contra hcon
      push_neg at hcon
      exact hz.2 ⟨lt_of_le_of_ne hzV.1 (Ne.symm h1), lt_of_le_of_ne hzV.2.1 h2,
        lt_of_le_of_ne hzV.2.2.1 h3,
        fun i hi ↦ lt_of_le_of_ne (hzV.2.2.2 i hi) (Ne.symm (hcon i hi))⟩
    refine hF (hne hzV) (hsmall k hk z hkz) (d := 168 * B ^ 2) ?_ (by linarith)
    rw [← Finset.add_sum_erase s _ hk]
    have hother : ∑ i ∈ s.erase k, gain (p i) z ≤ 3 * B ^ 2 * 8 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_separated s hr hsep hk)
        (by positivity : 0 ≤ 3 * B ^ 2))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hik, his⟩ := Finset.mem_erase.mp hi
      exact gain_other hB (hr k hk) (hr i his) (hpr k) (hpr i) hkz (hsep i his k hk hik)
    linarith [gain_self hB (hr k hk) (hpr k) hkz]
  -- comparison at the center
  set z₀ : ℂ := ((X / 2 : ℝ) : ℂ) with hz₀
  have hzr : z₀.re = X / 2 := Complex.ofReal_re _
  have hzi : z₀.im = 0 := Complex.ofReal_im _
  have hz₀U : z₀ ∈ U := by
    refine ⟨by rw [hzr]; exact hδX, by rw [hzr]; linarith, by rw [hzi, abs_zero]; positivity,
      fun i hi ↦ ?_⟩
    have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (z₀ - p i))
    rw [← dist_eq_norm, Complex.sub_re, hzr, hpr] at h1
    nlinarith [hrX i hi, hr i hi]
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hdiff hbd (subset_closure hz₀U)
  have hprod : exp (13 / 4 * (τ / X)) ≤ ∏ i ∈ s, ‖mirror (p i) z₀‖ := by
    rw [hτ, Finset.sum_div, Finset.mul_sum, exp_sum]
    exact Finset.prod_le_prod (fun i _ ↦ (exp_pos _).le) fun i hi ↦
      le_norm_mirror (p := p i) hX (hb i hi) (hrX i hi) (hy i hi)
  have hge : exp (-M + n * (13 / 4 * (τ / X)) - n * β * (X / 2)) ≤ ‖F z₀‖ := by
    calc _ = exp (-M) * exp (13 / 4 * (τ / X)) ^ n * exp (-(n * β) * z₀.re) := by
          rw [← exp_nat_mul, ← exp_add, ← exp_add, hzr]; congr 1; ring
      _ ≤ ‖g z₀‖ * (∏ i ∈ s, ‖mirror (p i) z₀‖) ^ n * exp (-(n * β) * z₀.re) := by gcongr
      _ = ‖F z₀‖ := by
          simp only [F, norm_mul, norm_pow, norm_prod, Complex.norm_exp, Complex.re_ofReal_mul]
  have hfin := exp_le_exp.mp (hge.trans hmax)
  have e : n * (13 / 4 * (τ / X)) - n * β * (X / 2) = 2 * (n * τ) / X := by
    rw [hβ]; field_simp; ring
  have h9 : 2 * (n * τ) / X ≤ 3 * M := by linarith
  rw [div_le_iff₀ hX] at h9
  linarith

end MMSE.Bounded
