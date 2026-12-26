import Bounded.HeatCloud

/-! Where the projected zeros have small total weight, the logarithmic derivative is small. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

variable {G h : ℂ → ℂ} {U : Set ℂ} {c w : ℂ} {R ρ M J Φ a B δ : ℝ} {n N : ℕ} {p : Fin n → ℂ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}

theorem sum_le_pad {α : Type*} (hn : n ≤ N) (e : α) (y : Fin n → α) {ψ : α → ℝ}
    (hψ : ∀ x, 0 ≤ ψ x) : ∑ j, ψ (y j) ≤ ∑ i, ψ (pad N e y i) := by
  rw [sum_pad hn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : (n : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith [hψ e]

/-- Inverse distances to the zeros are controlled by the weights. -/
theorem inv_le_weight (ha : 0 < a) (hφ : Coordinate φ L c ρ M J Φ) {q : ℂ}
    (h : weight a (φ w - φ q) ≤ 1) :
    w ≠ q ∧ ‖(w - q)⁻¹‖ ≤ M / a * weight a (φ w - φ q) := by
  set x := |φ w - φ q| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have h1 : a ≤ x := by
    unfold weight at h
    rw [div_le_one (by positivity)] at h
    linarith
  have h2 : x ≤ M * ‖w - q‖ := hφ.sub_le w q
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  have h3 : 0 < ‖w - q‖ := by
    by_contra hcon
    have : ‖w - q‖ = 0 := le_antisymm (not_lt.mp hcon) (norm_nonneg _)
    rw [this, mul_zero] at h2
    linarith
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp h3), ?_⟩
  rw [norm_inv]
  unfold weight
  rw [← hx, div_mul_div_comm, inv_eq_one_div, div_le_div_iff₀ h3 (by positivity)]
  nlinarith [mul_nonneg hM h3.le]

theorem IsList.light (hl : IsList G U c R p h) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (hφ : Coordinate φ L c ρ M J Φ) (hn : n ≤ N) (ha : 0 < a) (hw : w ∈ closedBall c R)
    (hload : load a (pad N 0 fun i ↦ φ (p i)) (φ w) ≤ 1) (hB : ‖logDeriv h w‖ ≤ B) :
    G w ≠ 0 ∧ ‖logDeriv G w‖ ≤ B + M / a ∧
      (0 < δ → closedBall w δ ⊆ closedBall c R → (∀ z ∈ closedBall w δ, ‖logDeriv h z‖ ≤ B) →
        ‖deriv (logDeriv G) w‖ ≤ B / δ + (M / a) ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  have hsum : ∑ i, weight a (φ w - φ (p i)) ≤ 1 :=
    (sum_le_pad hn (0 : ℝ) (fun i ↦ φ (p i)) (ψ := fun x ↦ weight a (φ w - x))
      fun x ↦ (weight_pos ha _).le).trans hload
  have hinv (i : Fin n) := inv_le_weight ha hφ (w := w) (q := p i)
    ((Finset.single_le_sum (f := fun i ↦ weight a (φ w - φ (p i)))
      (fun j _ ↦ (weight_pos ha _).le) (Finset.mem_univ i)).trans hsum)
  have hS : ∑ i, ‖(w - p i)⁻¹‖ ≤ M / a := by
    refine (Finset.sum_le_sum fun i _ ↦ (hinv i).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) hsum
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

end MMSE.Bounded
