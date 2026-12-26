import Bounded.SwarmHeat
import Bounded.Opposite

/-! The logarithmic derivative of a factor at a point whose surroundings contain no zeros,
in terms of the load at a nearby point. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

section Light

variable {G h : ℂ → ℂ} {U : Set ℂ} {c w : ℂ} {R ρ M J Φ a B δ : ℝ} {n N : ℕ} {p : Fin n → ℂ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}

/-- The logarithmic derivative in terms of the load. -/
theorem IsList.light_load (hl : IsList G U c R p h) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (hφ : Coordinate φ L c ρ M J Φ) (hn : n ≤ N) (ha : 0 < a) (hw : w ∈ closedBall c R)
    (hload : load a (pad N 0 fun i ↦ φ (p i)) (φ w) ≤ 1) (hB : ‖logDeriv h w‖ ≤ B) :
    G w ≠ 0 ∧ ‖logDeriv G w‖ ≤ B + M / a * load a (pad N 0 fun i ↦ φ (p i)) (φ w) ∧
      (0 < δ → closedBall w δ ⊆ closedBall c R → (∀ z ∈ closedBall w δ, ‖logDeriv h z‖ ≤ B) →
        ‖deriv (logDeriv G) w‖ ≤ B / δ +
          (M / a * load a (pad N 0 fun i ↦ φ (p i)) (φ w)) ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  have hsum0 : ∑ i, weight a (φ w - φ (p i)) ≤ load a (pad N 0 fun i ↦ φ (p i)) (φ w) :=
    sum_le_pad hn (0 : ℝ) (fun i ↦ φ (p i)) (ψ := fun x ↦ weight a (φ w - x))
      fun x ↦ (weight_pos ha _).le
  have hsum : ∑ i, weight a (φ w - φ (p i)) ≤ 1 := hsum0.trans hload
  have hinv (i : Fin n) := inv_le_weight ha hφ (w := w) (q := p i)
    ((Finset.single_le_sum (f := fun i ↦ weight a (φ w - φ (p i)))
      (fun j _ ↦ (weight_pos ha _).le) (Finset.mem_univ i)).trans hsum)
  have hS : ∑ i, ‖(w - p i)⁻¹‖ ≤ M / a * load a (pad N 0 fun i ↦ φ (p i)) (φ w) := by
    refine (Finset.sum_le_sum fun i _ ↦ (hinv i).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum0 (by positivity)
  have hwU := hUo.mem_nhds (hU hw)
  have hG0 : G w ≠ 0 := by
    rw [Ne, hl.zero_iff hU hw]
    exact fun ⟨i, hi⟩ ↦ (hinv i).1 hi.symm
  have hGd : DifferentiableOn ℂ G U := by
    refine DifferentiableOn.congr ((DifferentiableOn.fun_finset_prod fun i _ ↦ ?_).mul hl.diff)
      hl.eq
    fun_prop
  -- formula near the point
  have hlog : ∀ᶠ z in 𝓝 w, logDeriv G z = (∑ i, (z - p i)⁻¹) + logDeriv h z := by
    filter_upwards [hUo.eventually_mem (hU hw),
      (hGd.differentiableAt hwU).continuousAt.eventually_ne hG0] with z hz hGz
    rw [hl.eq z hz, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hGz
    have h1 : G =ᶠ[𝓝 z] fun z ↦ (∏ i, (z - p i)) * h z :=
      eventually_of_mem (hUo.mem_nhds hz) hl.eq
    rw [logDeriv_apply, h1.deriv_eq, h1.eq_of_nhds, ← logDeriv_apply,
      logDeriv_mul z (Finset.prod_ne_zero_iff.mpr hGz.1) hGz.2 (by fun_prop)
        (hl.diff.differentiableAt (hUo.mem_nhds hz)), logDeriv_prod hGz.1 fun i _ ↦ by fun_prop]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  refine ⟨hG0, ?_, fun hδ hδR hBδ ↦ ?_⟩
  · rw [hlog.self_of_nhds, add_comm B]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans hS) hB)
  · have hld : DifferentiableOn ℂ (logDeriv h) (closedBall w δ) := fun z hz ↦ by
      have hzU := hUo.mem_nhds (hU (hδR hz))
      exact (((hl.diff.deriv hUo).differentiableAt hzU).div (hl.diff.differentiableAt hzU)
        (hl.ne z (hδR hz))).differentiableWithinAt
    have h1 : ‖deriv (logDeriv h) w‖ ≤ B / δ :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
        (hld.diffContOnCl_ball subset_rfl) fun z hz ↦ hBδ z (sphere_subset_closedBall hz)
    have h2 : HasDerivAt (fun z ↦ (∑ i, (z - p i)⁻¹) + logDeriv h z)
        ((∑ i, -1 / (w - p i) ^ 2) + deriv (logDeriv h) w) w := by
      refine (HasDerivAt.fun_sum fun i _ ↦ ?_).add
        (hld.differentiableAt (closedBall_mem_nhds w hδ)).hasDerivAt
      exact ((hasDerivAt_id w).sub_const (p i)).inv (sub_ne_zero.mpr (hinv i).1)
    have hlog' : logDeriv G =ᶠ[𝓝 w] fun z ↦ (∑ i, (z - p i)⁻¹) + logDeriv h z := hlog
    rw [hlog'.deriv_eq, h2.deriv, add_comm (B / δ)]
    refine (norm_add_le _ _).trans (add_le_add ?_ h1)
    calc _ ≤ ∑ i, ‖(w - p i)⁻¹‖ ^ 2 := (norm_sum_le _ _).trans (le_of_eq
          (Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_div, norm_neg, norm_one, norm_pow, norm_inv, inv_pow, one_div]))
      _ ≤ (∑ i, ‖(w - p i)⁻¹‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) hS 2

end Light

variable {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {N : ℕ} {R₁ B K J Φ : ℝ} {y : Fin N → ℝ}

/-- The load at two points in an interval without nearby projected zeros. -/
theorem load_far {α r x₀ s u v : ℝ} (hα : 0 < α) (hαr : α ≤ r) (hs : ∑ i, push α r x₀ (y i) ≤ s)
    (hs0 : s < 4 * α * log (1 + r / α)) (hu : |u - x₀| ≤ r / 8) (hv : |v - x₀| ≤ r / 8) :
    load α y u ≤ 2 * load α y v ∧ load α y v ≤ 3 / r * s := by
  have hr : 0 < r := by linarith
  have h0 := near_card (n₀ := 0) y hα hr hs (by simpa using hs0)
  have hfar (i : Fin N) : r < |y i - x₀| := by
    by_contra! hcon
    have h1 : i ∈ Finset.univ.filter fun i ↦ |y i - x₀| ≤ r := by simpa using hcon
    exact absurd (Finset.card_pos.mpr ⟨i, h1⟩) (by omega)
  have hd {z : ℝ} (hz : |z - x₀| ≤ r / 8) (i : Fin N) :
      |y i - x₀| - r / 8 ≤ |z - y i| := by
    have : |y i - x₀| ≤ |z - x₀| + |z - y i| := by
      rw [show y i - x₀ = (z - x₀) - (z - y i) by ring]; exact abs_sub _ _
    linarith
  constructor
  · unfold load
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hd hu i
    have h2 := hfar i
    have h3 : |v - y i| ≤ |u - y i| + r / 4 := by
      rw [show v - y i = (u - y i) + ((v - x₀) - (u - x₀)) by ring]
      exact (abs_add_le _ _).trans (by linarith [abs_sub (v - x₀) (u - x₀)])
    unfold weight
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 / r by positivity))
    unfold load
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hd hv i
    have h2 := hfar i
    have h3 : push α r x₀ (y i) = 8 * α * r / (α + 5 * |y i - x₀|) := if_neg (not_le.mpr h2)
    rw [h3]
    unfold weight
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : r * (α + 5 * |y i - x₀|) ≤ 12 * r * (α + |v - y i|) := by nlinarith
    calc 2 * α * (r * (α + 5 * |y i - x₀|)) ≤ 2 * α * (12 * r * (α + |v - y i|)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

/-- Logarithmic derivative of a factor with drift, away from its zeros. -/
theorem Listed.fine {g : ℂ → ℂ → ℂ} {σ T t : ℝ} (h : Listed (shift g σ T t) φ R₁ B y)
    (hφ : Coordinate φ L 0 (2 * R₁) K J Φ) (hR₁ : 1 ≤ R₁) (hB : 0 ≤ B)
    (hφr : ∀ z ∈ closedBall (0 : ℂ) R₁, φ z = z.re) {α r x₀ s v : ℝ} {z : ℂ}
    (hα : 0 < α) (hαr : α ≤ r) (hs : ∑ i, push α r x₀ (y i) ≤ s)
    (hs0 : s < 4 * α * log (1 + r / α)) (hs1 : 6 * s ≤ r)
    (hz : ‖z + σ * (t - T)‖ ≤ R₁) (hzx : |z.re + σ * (t - T) - x₀| ≤ r / 8)
    (hv : |v - x₀| ≤ r / 8) :
    g t z ≠ 0 ∧ ‖logDeriv (g t) z‖ ≤ B + 2 * K / α * min 1 (load α y v) ∧
      ‖deriv (logDeriv (g t)) z‖ ≤ (1 + 2 * K / α) * (B + 2 * K / α * min 1 (load α y v)) := by
  obtain ⟨R, n, p, k, hn, hR1, hR2, hl, hy, hk⟩ := h
  have hr : 0 < r := by linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans (hφ.norm_le 0)
  set w := z + σ * (t - T) with hw
  have hback : w - σ * (t - T) = z := by rw [hw]; ring
  have hwm : w ∈ closedBall (0 : ℂ) R₁ := mem_closedBall_zero_iff.mpr hz
  have hφw : φ w = z.re + σ * (t - T) := by
    rw [hφr w hwm, hw, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.add_re,
      Complex.ofReal_re]
  obtain ⟨a1, a2⟩ := load_far (u := φ w) (v := v) hα hαr hs hs0 (by rw [hφw]; exact hzx) hv
  have a3 : 3 / r * s ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
  have a4 : min 1 (load α y v) = load α y v := min_eq_right (by linarith)
  have a5 := load_nonneg hα y v
  have a6 := load_nonneg hα y (φ w)
  rw [a4]
  have hball : closedBall w 1 ⊆ closedBall 0 (2 * R₁) := closedBall_subset_closedBall' (by
    rw [dist_zero_right]; linarith)
  have hkb : ∀ z ∈ closedBall w 1, ‖logDeriv k z‖ ≤ B := fun z hz ↦
    hk z (mem_closedBall.mp (hball hz))
  obtain ⟨e1, e2, e3⟩ := hl.light_load (δ := 1) isOpen_ball (closedBall_subset_ball hR2) hφ hn hα
    (closedBall_subset_closedBall (by linarith) hwm) (by rw [← hy]; linarith)
    (hkb w (mem_closedBall_self zero_le_one))
  have e4 := e3 one_pos (hball.trans (closedBall_subset_closedBall hR1.le)) hkb
  rw [← hy, logDeriv_shift, hback] at e2
  rw [← hy, deriv_logDeriv_shift, hback, div_one] at e4
  have e5 : shift g σ T t w = g t z := by unfold shift; rw [hback]
  have b1 : K / α * load α y (φ w) ≤ 2 * K / α * load α y v := by
    calc _ ≤ K / α * (2 * load α y v) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have b2 : 0 ≤ K / α * load α y (φ w) := by positivity
  have b3 : 2 * K / α * load α y v ≤ 2 * K / α :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨by rwa [← e5], e2.trans (by linarith), e4.trans ?_⟩
  have b4 : 0 ≤ 2 * K / α := by positivity
  nlinarith [mul_nonneg b4 hB, mul_nonneg b4 a5]

end MMSE.Bounded
