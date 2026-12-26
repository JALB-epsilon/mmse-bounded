import Bounded.Sized
import Bounded.Group
import Bounded.Path

/-! The Wronskian of two factors with opposite drifts has a two sided size bound. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {G₁ G₂ : ℂ → ℂ} {c : ℂ} {k k₀ k₁ r B₁ B₂ M : ℝ}

/-- Derivative of a function with an exponential factor. -/
theorem hasDerivAt_exp_mul {G : ℂ → ℂ} {a z : ℂ} (hG : DifferentiableAt ℂ G z) :
    HasDerivAt (fun z ↦ Complex.exp (a * z) * G z)
      (Complex.exp (a * z) * (a * G z + deriv G z)) z := by
  have h1 : HasDerivAt (fun z ↦ Complex.exp (a * z)) (Complex.exp (a * z) * (a * 1)) z :=
    ((hasDerivAt_id z).const_mul a).cexp
  exact (h1.mul hG.hasDerivAt).congr_deriv (by ring)

/-- The Wronskian on one time slice. -/
def slice (k : ℝ) (G₁ G₂ : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * k * G₁ z * G₂ z + deriv G₁ z * G₂ z - G₁ z * deriv G₂ z

theorem wronskian_twist {g₁ g₂ : ℂ → ℂ → ℂ} {t z : ℂ} (h₁ : DifferentiableAt ℂ (g₁ t) z)
    (h₂ : DifferentiableAt ℂ (g₂ t) z) :
    wronskian (twist k g₁) (twist (-k) g₂) t z = slice k (g₁ t) (g₂ t) z := by
  have e : Complex.exp (k * z) * Complex.exp (-k * z) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have e1 : deriv (twist k g₁ t) z = _ := (hasDerivAt_exp_mul (a := k) h₁).deriv
  have e2 : deriv (twist (-k) g₂ t) z = _ := (hasDerivAt_exp_mul (a := -k) h₂).deriv
  rw [wronskian, e1, e2]
  simp only [twist, slice]
  linear_combination (2 * k * g₁ t z * g₂ t z + deriv (g₁ t) z * g₂ t z -
    g₁ t z * deriv (g₂ t) z) * e

theorem norm_exp_mul (k : ℝ) (z : ℂ) : ‖Complex.exp (k * z)‖ = exp (k * z.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]

/-- Upper bound. -/
theorem norm_slice_le (hr : 1 ≤ r) (hk : 0 < k) (hk₁ : k ≤ k₁)
    (hG₁ : Sized G₁ c r B₁ M) (hG₂ : Sized G₂ c r B₂ M) {z : ℂ} (hz : z ∈ ball c (24 * r)) :
    ‖slice k G₁ G₂ z‖ ≤ (2 * k₁ + 2) * exp (B₁ + B₂ + 2 * M) := by
  have hsub : closedBall z 1 ⊆ ball c (32 * r) :=
    closedBall_subset_ball' (by linarith [mem_ball.mp hz])
  have hd {G : ℂ → ℂ} {B : ℝ} (hG : Sized G c r B M) : ‖deriv G z‖ ≤ exp (B + M) := by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      (hG.diff.diffContOnCl_ball hsub) fun w hw ↦ hG.upper w (hsub (sphere_subset_closedBall hw))
    rwa [div_one] at this
  have hzb := hsub (mem_closedBall_self zero_le_one)
  have a1 := hG₁.upper z hzb
  have a2 := hG₂.upper z hzb
  have h1 : exp (B₁ + B₂ + 2 * M) = exp (B₁ + M) * exp (B₂ + M) := by rw [← exp_add]; ring_nf
  have m1 : ‖2 * (k : ℂ) * G₁ z * G₂ z‖ ≤ 2 * k₁ * (exp (B₁ + M) * exp (B₂ + M)) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hk.le, mul_assoc]
    exact mul_le_mul (by linarith) (mul_le_mul a1 a2 (norm_nonneg _) (exp_pos _).le)
      (by positivity) (by linarith)
  have m2 : ‖deriv G₁ z * G₂ z‖ ≤ exp (B₁ + M) * exp (B₂ + M) := by
    rw [norm_mul]; exact mul_le_mul (hd hG₁) a2 (norm_nonneg _) (exp_pos _).le
  have m3 : ‖G₁ z * deriv G₂ z‖ ≤ exp (B₁ + M) * exp (B₂ + M) := by
    rw [norm_mul]; exact mul_le_mul a1 (hd hG₂) (norm_nonneg _) (exp_pos _).le
  unfold slice
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (2 * (k : ℂ) * G₁ z * G₂ z) (deriv G₁ z * G₂ z)
  rw [h1]
  linarith

/-- Lower bound at one point. -/
theorem exists_slice_ge (hr : 1 ≤ r) (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hM : 1 ≤ M)
    (hs : 1000 / k₀ * M ≤ r) (hG₁ : Sized G₁ c r B₁ M) (hG₂ : Sized G₂ c r B₂ M) :
    ∃ w ∈ closedBall c (3 / 4 * r),
      exp (B₁ + B₂ - (737 + 250 / k₀) * M) ≤ ‖slice k G₁ G₂ w‖ := by
  have hk' : 0 < k := hk₀.trans_le hk
  have hM0 : 0 < M := one_pos.trans_le hM
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨y, hy, hlow⟩ := hG₁.common_height hG₂ hr0 hM0 (c.im - r / 2)
  set l := 250 * M / k with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 250 / k₀ * M := by
    rw [hl, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hk₀ hk
  have hlr : l ≤ r / 4 := by
    have : 1000 / k₀ * M = 4 * (250 / k₀ * M) := by ring
    linarith
  have hkl : k * l = 250 * M := by rw [hl]; field_simp
  let z : ℝ → ℂ := fun x ↦ (x : ℂ) + y * Complex.I
  have hzim (x : ℝ) : (z x).im = y := by simp [z]
  have hzre (x : ℝ) : (z x).re = x := by simp [z]
  have hzb {x : ℝ} (hx : x ∈ Icc c.re (c.re + l)) : z x ∈ closedBall c (3 / 4 * r) := by
    rw [mem_closedBall_iff_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hzim, hzre]
    have h1 : |x - c.re| ≤ r / 4 := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h2 : |y - c.im| ≤ r / 2 := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    linarith
  by_contra hcon
  push_neg at hcon
  have hz5 {x : ℝ} (hx : x ∈ Icc c.re (c.re + l)) : z x ∈ closedBall c (5 * r) :=
    closedBall_subset_closedBall (by linarith) (hzb hx)
  have hz32 {x : ℝ} (hx : x ∈ Icc c.re (c.re + l)) : z x ∈ ball c (32 * r) :=
    closedBall_subset_ball (by linarith) (hzb hx)
  let E₁ : ℂ → ℂ := fun z ↦ Complex.exp (k * z) * G₁ z
  let E₂ : ℂ → ℂ := fun z ↦ Complex.exp (-k * z) * G₂ z
  have hE₂ (x : ℝ) : ‖E₂ (z x)‖ = exp (-(k * x)) * ‖G₂ (z x)‖ := by
    rw [norm_mul, ← Complex.ofReal_neg, norm_exp_mul, hzre, neg_mul]
  have hE₁ (x : ℝ) : ‖E₁ (z x)‖ = exp (k * x) * ‖G₁ (z x)‖ := by
    rw [norm_mul, norm_exp_mul, hzre]
  have hE₂l {x : ℝ} (hx : x ∈ Icc c.re (c.re + l)) :
      exp (-(k * x) + (B₂ - 245 * M)) ≤ ‖E₂ (z x)‖ := by
    rw [hE₂, exp_add]
    exact mul_le_mul_of_nonneg_left (hlow _ (hz5 hx) (hzim x)).2 (exp_pos _).le
  have hE₂0 {x : ℝ} (hx : x ∈ Icc c.re (c.re + l)) : E₂ (z x) ≠ 0 :=
    norm_pos_iff.mp ((exp_pos _).trans_le (hE₂l hx))
  let u : ℝ → ℂ := fun x ↦ E₁ (z x) / E₂ (z x)
  have hzd (x : ℝ) : HasDerivAt z 1 x := by
    simpa [z] using (hasDerivAt_id x).ofReal_comp.add_const (y * Complex.I)
  have hu {x : ℝ} (hx : x ∈ Icc c.re (c.re + l)) :
      HasDerivAt u (slice k G₁ G₂ (z x) / E₂ (z x) ^ 2) x := by
    have hn := isOpen_ball.mem_nhds (hz32 hx)
    have e1 := (hasDerivAt_exp_mul (a := k) (hG₁.diff.differentiableAt hn)).comp x (hzd x)
    have e2 := (hasDerivAt_exp_mul (a := -k) (hG₂.diff.differentiableAt hn)).comp x (hzd x)
    refine (e1.div e2 (hE₂0 hx)).congr_deriv ?_
    have e : Complex.exp (k * z x) * Complex.exp (-k * z x) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    simp only [Function.comp_apply]
    congr 1
    simp only [slice]
    linear_combination (2 * k * G₁ (z x) * G₂ (z x) + deriv G₁ (z x) * G₂ (z x) -
      G₁ (z x) * deriv G₂ (z x)) * e
  set X := c.re + l with hX
  have hle : c.re ≤ X := by linarith
  -- the total change of the ratio is small
  have hdu : ∀ x ∈ Ico c.re X, ‖slice k G₁ G₂ (z x) / E₂ (z x) ^ 2‖ ≤
      exp (2 * (k * X) + B₁ - B₂ - (247 + 250 / k₀) * M) := by
    intro x hx
    have hxI := Ico_subset_Icc_self hx
    have h1 := (hcon _ (hzb hxI)).le
    have h2 := pow_le_pow_left₀ (exp_pos _).le (hE₂l hxI) 2
    rw [norm_div, norm_pow, div_le_iff₀ ((pow_pos (exp_pos _) 2).trans_le h2)]
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    have h3 : k * x ≤ k * X := mul_le_mul_of_nonneg_left hx.2.le hk'.le
    linarith
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx ↦ (hu hx).hasDerivWithinAt) hdu X (right_mem_Icc.mpr hle)
  rw [show X - c.re = l by rw [hX]; ring] at h1
  have h2 : l ≤ exp (250 / k₀ * M) := hl1.trans (by linarith [add_one_le_exp (250 / k₀ * M)])
  have h3 : ‖u X - u c.re‖ ≤ exp (2 * (k * X) + B₁ - B₂ - 247 * M) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    linarith
  -- but the two values are very different
  have hXI : X ∈ Icc c.re (c.re + l) := right_mem_Icc.mpr hle
  have hcI : c.re ∈ Icc c.re (c.re + l) := left_mem_Icc.mpr hle
  have h4 : exp (2 * (k * X) + B₁ - B₂ - 246 * M) ≤ ‖u X‖ := by
    simp only [u]
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr (hE₂0 hXI)), hE₂, hE₁]
    have e1 := (hlow _ (hz5 hXI) (hzim X)).1
    have e2 := hG₂.upper _ (hz32 hXI)
    calc _ ≤ exp (2 * (k * X) + B₁ - B₂ - 246 * M) * (exp (-(k * X)) * exp (B₂ + M)) := by
          gcongr
      _ = exp (k * X) * exp (B₁ - 245 * M) := by
          rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (exp_pos _).le
  have h5 : ‖u c.re‖ ≤ exp (2 * (k * X) + B₁ - B₂ - 254 * M) := by
    simp only [u]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hE₂0 hcI)), hE₁]
    have e1 := hG₁.upper _ (hz32 hcI)
    refine (mul_le_mul_of_nonneg_left e1 (exp_pos _).le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (hE₂l hcI) (exp_pos _).le))
    rw [← exp_add, ← exp_add, exp_le_exp, hX, mul_add, hkl]
    linarith
  have h6 : ‖u X‖ ≤ ‖u X - u c.re‖ + ‖u c.re‖ := by
    simpa using norm_add_le (u X - u c.re) (u c.re)
  have h7 : exp (2 * (k * X) + B₁ - B₂ - 247 * M) =
      exp (2 * (k * X) + B₁ - B₂ - 246 * M) * exp (-M) := by rw [← exp_add]; ring_nf
  have h8 : exp (2 * (k * X) + B₁ - B₂ - 254 * M) =
      exp (2 * (k * X) + B₁ - B₂ - 246 * M) * exp (-(8 * M)) := by rw [← exp_add]; ring_nf
  have h9 : exp (-M) ≤ 0.4 := by
    refine (exp_le_exp.mpr (neg_le_neg hM)).trans ?_
    linarith [exp_neg_one_lt_d9]
  have h10 : exp (-(8 * M)) ≤ 0.4 := (exp_le_exp.mpr (by linarith)).trans h9
  have h11 := exp_pos (2 * (k * X) + B₁ - B₂ - 246 * M)
  rw [h7] at h3
  rw [h8] at h5
  nlinarith

/-- Two sided bound for the Wronskian. -/
theorem sized_slice (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hk₁ : k ≤ k₁) (hM : 1 ≤ M)
    (hs : (1000 + 1000 / k₀ + 2 * k₁) * M ≤ r) (hG₁ : Sized G₁ c r B₁ M)
    (hG₂ : Sized G₂ c r B₂ M) :
    Sized (slice k G₁ G₂) c (3 / 4 * r) (B₁ + B₂) ((1000 + 1000 / k₀ + 2 * k₁) * M) := by
  have hk' : 0 < k := hk₀.trans_le hk
  have hk1' : 0 < k₁ := hk'.trans_le hk₁
  have hq : 0 < 1000 / k₀ := by positivity
  have hq' : 0 < 250 / k₀ := by positivity
  have hq'' : 1000 / k₀ = 4 * (250 / k₀) := by ring
  have hr : 1 ≤ r := by nlinarith
  have hsub : ball c (32 * (3 / 4 * r)) ⊆ ball c (32 * r) := ball_subset_ball (by linarith)
  refine ⟨?_, fun z hz ↦ ?_, ?_⟩
  · have h1 := hG₁.diff.mono hsub
    have h2 := hG₂.diff.mono hsub
    exact (((h1.const_mul (2 * (k : ℂ))).mul h2).add ((h1.deriv isOpen_ball).mul h2)).sub
      (h1.mul (h2.deriv isOpen_ball))
  · refine (norm_slice_le hr hk' hk₁ hG₁ hG₂ (by
      rwa [show 24 * r = 32 * (3 / 4 * r) by ring])).trans ?_
    have h1 : 2 * k₁ + 2 ≤ exp ((2 * k₁ + 2) * M) := by
      have := add_one_le_exp ((2 * k₁ + 2) * M)
      nlinarith
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith
  · obtain ⟨w, hw, hlow⟩ := exists_slice_ge hr hk₀ hk hM (by nlinarith) hG₁ hG₂
    refine ⟨w, hw, le_trans (exp_le_exp.mpr ?_) hlow⟩
    nlinarith

end MMSE.Bounded
