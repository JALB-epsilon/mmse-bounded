import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! An entire function that is small on a segment is small on a disc. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two

variable {f : ℂ → ℂ} {M m : ℝ}

/-- The map of the right half plane onto the unit disc. -/
def half_disc (u : ℂ) : ℂ := (u - 1) / (u + 1)

theorem half_disc_norm {u : ℂ} (hu : 0 ≤ u.re) : u + 1 ≠ 0 ∧ ‖half_disc u‖ ≤ 1 := by
  have h0 : u + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  refine ⟨h0, ?_⟩
  rw [half_disc, norm_div, div_le_one (norm_pos_iff.mpr h0)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im]
  nlinarith

/-- Interpolation with an exponent of at most one half. -/
theorem interp_le (hm : 0 < m) (hmM : m ≤ M) {x : ℝ} (hx : x ≤ 1 / 2) :
    m ^ (1 - x) * M ^ x ≤ √(m * M) := by
  have hM0 : 0 < M := hm.trans_le hmM
  have h2 : m ^ (1 - x) * M ^ x = √(m * M) * (m / M) ^ (1 / 2 - x) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hm.le hM0.le, Real.div_rpow hm.le hM0.le,
      show 1 - x = 1 / 2 + (1 / 2 - x) by ring, Real.rpow_add hm, mul_assoc, mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (M ^ (1 / 2 : ℝ)), mul_div_assoc, ← Real.rpow_sub hM0]
    congr 2
    ring
  rw [h2]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one (by positivity) ?_
    (by linarith))
  rw [div_le_one hM0]
  exact hmM

/-- One side of the segment. -/
theorem small_side (hf : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z)
    (hM : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ M) (hm : 0 < m)
    (hmM : m ≤ M) (h : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ m) {σ : ℝ} (hσ : |σ| = 1) {w : ℂ}
    (h0 : 0 ≤ σ * w.im) (h1 : σ * w.im ≤ Real.pi / 4) :
    ‖f (half_disc (Complex.exp w))‖ ≤ √(m * M) := by
  have hpi := Real.pi_pos
  have hM0 : 0 < M := hm.trans_le hmM
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  -- the strip with real part between zero and one
  let e : ℂ → ℂ := fun s ↦ (σ * (Real.pi / 2) : ℝ) * Complex.I * s
  have e_im (s : ℂ) : (e s).im = σ * (Real.pi / 2) * s.re := by
    simp only [e, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hre {s : ℂ} (hs : s.re ∈ Icc (0 : ℝ) 1) : 0 ≤ (Complex.exp (e s)).re := by
    rw [Complex.exp_re, e_im]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h2 : Real.cos (σ * (Real.pi / 2) * s.re) = Real.cos (Real.pi / 2 * s.re) := by
      rcases abs_eq (zero_le_one) |>.mp hσ with h3 | h3
      · rw [h3, one_mul]
      · rw [h3, ← Real.cos_neg]; ring_nf
    rw [h2]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  let g : ℂ → ℂ := fun s ↦ f (half_disc (Complex.exp (e s)))
  have hgM {s : ℂ} (hs : s.re ∈ Icc (0 : ℝ) 1) : ‖g s‖ ≤ M := hM _ (half_disc_norm (hre hs)).2
  have hgd {s : ℂ} (hs : s.re ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℂ g s := by
    have h2 : DifferentiableAt ℂ (fun s ↦ Complex.exp (e s)) s := by fun_prop
    exact (hf _ (half_disc_norm (hre hs)).2).comp s ((h2.sub_const 1).div (h2.add_const 1) (half_disc_norm (hre hs)).1)
  have hd : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    refine ⟨fun s hs ↦ (hgd (Ioo_subset_Icc_self hs)).differentiableWithinAt, fun s hs ↦ ?_⟩
    rw [Complex.HadamardThreeLines.verticalStrip, Complex.closure_preimage_re,
      closure_Ioo zero_ne_one] at hs
    exact (hgd hs).continuousAt.continuousWithinAt
  have hB : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hgM hs
  have hleft : ∀ s ∈ Complex.re ⁻¹' {0}, ‖g s‖ ≤ m := by
    intro s hs
    have hs0 : s.re = 0 := hs
    have h2 : e s = ((-(σ * (Real.pi / 2) * s.im) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [e, hs0]
      · rw [e_im, hs0, mul_zero, Complex.ofReal_im]
    have h3 : half_disc (Complex.exp (e s)) = ((half_disc (Complex.exp (e s))).re : ℂ) := by
      rw [h2, ← Complex.ofReal_exp, half_disc]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
        Complex.ofReal_re]
    have h4 := (Complex.abs_re_le_norm _).trans
      (half_disc_norm (hre (s := s) (by rw [hs0]; simp))).2
    change ‖f (half_disc (Complex.exp (e s)))‖ ≤ m
    rw [h3]
    exact h _ h4
  have hright : ∀ s ∈ Complex.re ⁻¹' {1}, ‖g s‖ ≤ M := fun s hs ↦ hgM (by
    have hs1 : s.re = 1 := hs
    rw [hs1]; simp)
  -- the given point
  let s : ℂ := w / ((σ * (Real.pi / 2) : ℝ) * Complex.I)
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hσ; exact zero_ne_one hσ
  have hne : ((σ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero hσ0 (by positivity)) Complex.I_ne_zero
  have hes : e s = w := mul_div_cancel₀ _ hne
  have hs : σ * w.im = Real.pi / 2 * s.re := by
    rw [← hes, e_im]
    linear_combination (Real.pi / 2 * s.re) * hσ2
  have hs0 : 0 ≤ s.re := by
    by_contra! h2
    nlinarith
  have hs1 : s.re ≤ 1 / 2 := by
    by_contra! h2
    nlinarith
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' g (z := s)
    ⟨hs0, by linarith⟩ hd hB hleft hright
  change ‖f (half_disc (Complex.exp (e s)))‖ ≤ _ at key
  rw [hes] at key
  refine key.trans ?_
  exact interp_le hm hmM hs1

/-- **Small on a segment implies small on a disc.** -/
theorem small_disc (hf : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z)
    (hM : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ M) (hm : 0 < m)
    (hmM : m ≤ M) (h : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖f z‖ ≤ √(m * M) := by
  have h1 : 1 - z ≠ 0 := fun h ↦ by
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hz
    norm_num at hz
  have h2 : 1 + z ≠ 0 := fun h ↦ by
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz
    norm_num at hz
  set u := (1 + z) / (1 - z) with hu
  have hu0 : u ≠ 0 := div_ne_zero h2 h1
  have hback : half_disc (Complex.exp (Complex.log u)) = z := by
    rw [Complex.exp_log hu0, half_disc, hu]
    have h3 : (1 + z) / (1 - z) + 1 ≠ 0 := by
      have : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
      rw [this]
      exact div_ne_zero two_ne_zero h1
    field_simp
    ring
  -- the argument is at most a quarter of `π`
  have harg : |u.arg| ≤ Real.pi / 4 := by
    have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
    have him := (Complex.abs_im_le_norm z).trans hz
    have hN : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1
    have e1 : u.re = (1 - z.re ^ 2 - z.im ^ 2) / Complex.normSq (1 - z) := by
      rw [hu, Complex.div_re]
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      field_simp
      ring
    have e2 : u.im = 2 * z.im / Complex.normSq (1 - z) := by
      rw [hu, Complex.div_im]
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      field_simp
      ring
    have him' := abs_le.mp him
    have h4 : z.re ^ 2 + z.im ^ 2 ≤ 1 / 8 := by nlinarith
    have hre0 : 0 < u.re := by
      rw [e1]
      exact div_pos (by linarith) hN
    have h5 : |u.im| ≤ u.re := by
      rw [e1, e2, abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN, abs_mul, abs_two]
      linarith
    have h6 := abs_le.mp h5
    rw [Complex.arg_of_re_nonneg hre0.le, abs_le, ← Real.arctan_one, ← Real.arctan_neg]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have h7 : Real.arcsin (u.im / ‖u‖) = Real.arctan (u.im / u.re) := by
      have h8 := Complex.arg_of_re_nonneg hre0.le
      rw [← h8, ← Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre0))
        (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre0)), Complex.tan_arg]
    rw [h7]
    constructor
    · refine Real.arctan_strictMono.monotone ?_
      rw [le_div_iff₀ hre0]; linarith
    · refine Real.arctan_strictMono.monotone ?_
      rw [div_le_iff₀ hre0]; linarith
  have harg' := abs_le.mp harg
  rw [← hback]
  rcases le_total 0 u.arg with h3 | h3
  · exact small_side hf hM hm hmM h (σ := 1) (by simp) (by rw [Complex.log_im]; linarith)
      (by rw [Complex.log_im]; linarith [harg'.2])
  · exact small_side hf hM hm hmM h (σ := -1) (by simp) (by rw [Complex.log_im]; linarith)
      (by rw [Complex.log_im]; linarith [harg'.1])

/-- **Small on a small disc implies small on a large disc.** -/
theorem small_grow (hf : Differentiable ℂ f) {r : ℝ} (hr : 1 / 4 < r)
    (hM : ∀ z, ‖z‖ ≤ 4 * r ^ 2 → ‖f z‖ ≤ M) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ z, ‖z‖ ≤ 1 / 4 → ‖f z‖ ≤ m) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ √(m * M) := by
  rcases le_total ‖z‖ (1 / 4) with hz1 | hz1
  · refine (h z hz1).trans (Real.le_sqrt_of_sq_le ?_)
    rw [sq]; exact mul_le_mul_of_nonneg_left hmM hm.le
  have hr0 : 0 < r := by linarith
  set L := 2 * Real.log (4 * r) with hL
  have hL0 : 0 < L := mul_pos two_pos (Real.log_pos (by linarith))
  have eL : Real.exp L = 16 * r ^ 2 := by
    rw [hL, two_mul, Real.exp_add, Real.exp_log (by positivity)]; ring
  let e : ℂ → ℂ := fun s ↦ (1 / 4 : ℂ) * Complex.exp (L * s)
  have en (s : ℂ) : ‖e s‖ = 1 / 4 * Real.exp (L * s.re) := by
    simp only [e]
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    norm_num
  have eb {s : ℂ} (hs : s.re ≤ 1) : ‖e s‖ ≤ 4 * r ^ 2 := by
    rw [en]
    have h1 : Real.exp (L * s.re) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    rw [eL] at h1
    linarith
  have hd : Differentiable ℂ fun s ↦ f (e s) := hf.comp (by fun_prop)
  have hz0 : 0 < ‖z‖ := by linarith
  have h4z : (4 * z : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (norm_pos_iff.mp hz0)
  let s : ℂ := Complex.log (4 * z) / L
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hes : e s = z := by
    simp only [e, s]
    rw [mul_div_cancel₀ _ hLC, Complex.exp_log h4z]; ring
  have hsre : s.re = Real.log (4 * ‖z‖) / L := by
    simp only [s]
    rw [Complex.div_ofReal_re, Complex.log_re, norm_mul, Complex.norm_ofNat]
  have hs0 : 0 ≤ s.re := by
    rw [hsre]; exact div_nonneg (Real.log_nonneg (by linarith)) hL0.le
  have hs1 : s.re ≤ 1 / 2 := by
    rw [hsre, div_le_iff₀ hL0]
    have := Real.log_le_log (by positivity) (show 4 * ‖z‖ ≤ 4 * r by linarith)
    rw [hL]; linarith
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    (fun s ↦ f (e s)) (z := s) (a := m) (b := M) ⟨hs0, by linarith⟩ hd.diffContOnCl
    ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM _ (eb hs.2)⟩
    (fun s hs ↦ h _ (by
      have : s.re = 0 := hs
      rw [en, this, mul_zero, Real.exp_zero, mul_one]))
    (fun s hs ↦ hM _ (eb (le_of_eq hs)))
  beta_reduce at key
  rw [hes] at key
  exact key.trans (interp_le hm hmM hs1)

/-- A bound of the derivative turns an integral into a pointwise bound. -/
theorem cube_le {g : ℝ → ℂ} (hg : Differentiable ℝ g) (hM : 0 < M)
    (h0 : ∀ x, |x| ≤ 1 → ‖g x‖ ≤ M) (h1 : ∀ x, |x| ≤ 1 → ‖deriv g x‖ ≤ M) {x : ℝ} (hx : |x| ≤ 1) :
    ‖g x‖ ^ 3 ≤ 8 * M * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 := by
  set s := ‖g x‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  set δ := s / (2 * M) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith [h0 x hx]
  have hx' := abs_le.mp hx
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ : ∃ p, -1 ≤ p ∧ p + δ ≤ 1 ∧ p ≤ x ∧ x ≤ p + δ := by
    rcases le_total x 0 with h | h
    · exact ⟨x, hx'.1, by linarith, le_rfl, by linarith⟩
    · exact ⟨x - δ, by linarith, by linarith, by linarith, by linarith⟩
  have hlow (y : ℝ) (hy : y ∈ Icc p (p + δ)) : (s / 2) ^ 2 ≤ ‖g y‖ ^ 2 := by
    have h2 : ‖g y - g x‖ ≤ M * ‖y - x‖ := by
      refine (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ hg t) (fun t ht ↦ h1 t (abs_le.mpr ht)) (abs_le.mp hx)
        ⟨hp1.trans hy.1, hy.2.trans hp2⟩
    have h3 : ‖y - x‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have h4 : M * ‖y - x‖ ≤ s / 2 := by
      refine (mul_le_mul_of_nonneg_left h3 hM.le).trans (le_of_eq ?_)
      rw [hδ]; field_simp
    have h5 : s ≤ ‖g y‖ + ‖g y - g x‖ := by
      have : g x = g y - (g y - g x) := by ring
      rw [hs]
      nth_rw 1 [this]
      exact norm_sub_le _ _
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc : Continuous fun y ↦ ‖g y‖ ^ 2 := (hg.continuous.norm).pow 2
  have h6 : δ * (s / 2) ^ 2 ≤ ∫ y in p..(p + δ), ‖g y‖ ^ 2 := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := p) (b := p + δ) (by linarith)
      (f := fun _ ↦ (s / 2) ^ 2) intervalIntegrable_const (hc.intervalIntegrable _ _) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h7 : ∫ y in p..(p + δ), ‖g y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hp1 (by linarith) hp2
      (Eventually.of_forall fun y ↦ sq_nonneg _) (hc.intervalIntegrable _ _)
  have h8 : s ^ 3 = 8 * M * (δ * (s / 2) ^ 2) := by rw [hδ]; field_simp; ring
  rw [h8]
  exact mul_le_mul_of_nonneg_left (h6.trans h7) (by positivity)

/-- **Small energy on a segment implies small on a disc.** -/
theorem disc_of_energy (hf : Differentiable ℂ f) (hM : 0 < M) (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖f z‖ ^ 6 ≤ 8 * M ^ 4 * ∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2 := by
  set E := ∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2 with hE
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
  have hg (x : ℝ) : HasDerivAt (fun y : ℝ ↦ f y) (deriv f x) x := (hf x).hasDerivAt.comp_ofReal
  have hd (x : ℝ) (hx : |x| ≤ 1) : ‖deriv (fun y : ℝ ↦ f y) x‖ ≤ M := by
    rw [(hg x).deriv]
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (x : ℂ)) (R := 1) one_pos
      hf.diffContOnCl fun w hw ↦ hb w (by
        have h1 : ‖w‖ ≤ ‖w - x‖ + ‖(x : ℂ)‖ := by
          simpa using norm_add_le (w - x) (x : ℂ)
        rw [mem_sphere, dist_eq_norm] at hw
        rw [hw, Complex.norm_real, Real.norm_eq_abs] at h1
        linarith)
    simpa using this
  have hcube (x : ℝ) (hx : |x| ≤ 1) : ‖f x‖ ^ 3 ≤ 8 * M * E :=
    cube_le (fun x ↦ (hg x).differentiableAt) hM (fun x hx ↦ hb x (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith)) hd hx
  -- an arbitrary larger bound on the segment
  have key (m : ℝ) (hm : 0 < m) (hm3 : 8 * M * E ≤ m ^ 3) : ‖f z‖ ^ 6 ≤ m ^ 3 * M ^ 3 := by
    rcases le_total m M with h | h
    · have h1 := small_disc (fun z _ ↦ hf z) (fun z hz ↦ hb z (by linarith)) hm h
        (fun x hx ↦ le_of_pow_le_pow_left₀ (by norm_num) hm.le ((hcube x hx).trans hm3)) hz
      calc ‖f z‖ ^ 6 ≤ √(m * M) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h1 6
        _ = (√(m * M) ^ 2) ^ 3 := by ring
        _ = m ^ 3 * M ^ 3 := by rw [Real.sq_sqrt (by positivity)]; ring
    · calc ‖f z‖ ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ (norm_nonneg _) (hb z (by linarith)) 6
        _ = M ^ 3 * M ^ 3 := by ring
        _ ≤ m ^ 3 * M ^ 3 := by gcongr
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hq : 0 < 8 * M * E + ε / M ^ 3 := by positivity
  have h3 : ((8 * M * E + ε / M ^ 3) ^ (1 / 3 : ℝ)) ^ 3 = 8 * M * E + ε / M ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_one _
  have h2 := key ((8 * M * E + ε / M ^ 3) ^ (1 / 3 : ℝ)) (Real.rpow_pos_of_pos hq _) (by
    rw [h3]
    have : 0 < ε / M ^ 3 := by positivity
    linarith)
  rw [h3] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

end MMSE.Two
