import Bounded.Zeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The list of all zeros inside a circle, and its power sums. -/

noncomputable section
open Set Metric Real ComplexConjugate

namespace MMSE.Bounded

variable {G h : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ} {n : ℕ} {p : Fin n → ℂ}

/-- `p` lists the zeros of `G` in the disc, with multiplicity. -/
structure IsList (G : ℂ → ℂ) (U : Set ℂ) (c : ℂ) (R : ℝ) {n : ℕ} (p : Fin n → ℂ)
    (h : ℂ → ℂ) : Prop where
  mem : ∀ i, p i ∈ ball c R
  diff : DifferentiableOn ℂ h U
  eq : ∀ z ∈ U, G z = (∏ i, (z - p i)) * h z
  ne : ∀ z ∈ closedBall c R, h z ≠ 0

theorem IsList.zero_iff (hl : IsList G U c R p h) (hU : closedBall c R ⊆ U) {z : ℂ}
    (hz : z ∈ closedBall c R) : G z = 0 ↔ ∃ i, p i = z := by
  rw [hl.eq z (hU hz), mul_eq_zero, or_iff_left (hl.ne z hz), Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- A list with all the zeros exists when there are none on the circle. -/
theorem exists_list (hR : 0 < R) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (hG : DifferentiableOn ℂ G U) (hs : ∀ z ∈ sphere c R, G z ≠ 0) :
    ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), IsList G U c R p h := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open hUo hU
  rw [cthickening_closedBall hδ.le hR.le] at hδU
  set T := δ + R with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall c T).exists_bound_of_continuousOn
    (hG.continuousOn.mono hδU)
  obtain ⟨w, hw⟩ : (sphere c R).Nonempty := NormedSpace.sphere_nonempty.mpr hR.le
  have hwR : ‖w - c‖ = R := mem_sphere_iff_norm.mp hw
  have hGw : 0 < ‖G w‖ := norm_pos_iff.mpr (hs w hw)
  -- the gain from each zero
  set e := (T ^ 2 - R ^ 2) ^ 2 / T ^ 2 with he
  have hTR : 0 < T ^ 2 - R ^ 2 := by nlinarith
  have he0 : 0 < e := by positivity
  set κ := √(1 + e / (4 * R ^ 2)) with hκ
  have hκ1 : 1 < κ := by
    rw [hκ, Real.lt_sqrt zero_le_one]
    have : 0 < e / (4 * R ^ 2) := by positivity
    linarith
  have hκ2 : κ ^ 2 = 1 + e / (4 * R ^ 2) := Real.sq_sqrt (by positivity)
  have hgain {q : ℂ} (hq : ‖q - c‖ ≤ R) : κ * ‖w - q‖ ≤ ‖mirrored T (q - c) (w - c)‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    have h1 : ‖w - q‖ ≤ 2 * R := by
      calc ‖w - q‖ = ‖(w - c) - (q - c)‖ := by congr 1; ring
        _ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    have h2 : e ≤ (T ^ 2 - ‖q - c‖ ^ 2) * (T ^ 2 - ‖w - c‖ ^ 2) / T ^ 2 := by
      rw [he, hwR, sq (T ^ 2 - R ^ 2)]
      have := pow_le_pow_left₀ (norm_nonneg _) hq 2
      gcongr
    have h3 : ‖w - q‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (w - q)]
    rw [norm_mirrored_sq hT0, mul_pow, hκ2, sub_sub_sub_cancel_right, add_mul, one_mul]
    have h4 : e / (4 * R ^ 2) * ‖w - q‖ ^ 2 ≤ e / (4 * R ^ 2) * (4 * R ^ 2) := by gcongr
    rw [div_mul_cancel₀ _ (by positivity)] at h4
    linarith
  -- a bound for the number of zeros in any partial list
  have hcard {n : ℕ} {p : Fin n → ℂ} {h : ℂ → ℂ} (hp : ∀ i, ‖p i - c‖ ≤ R)
      (hd : DifferentiableOn ℂ h U) (heq : ∀ z ∈ U, G z = (∏ i, (z - p i)) * h z) :
      κ ^ n * ‖G w‖ ≤ B := by
    let F : ℂ → ℂ := fun z ↦ (∏ i, mirrored T (p i - c) (z - c)) * h z
    have hF : DifferentiableOn ℂ F U := by
      refine DifferentiableOn.mul (DifferentiableOn.fun_finset_prod fun i _ ↦ ?_) hd
      unfold mirrored
      fun_prop
    have h1 : ‖F w‖ ≤ B := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := c) (r := T))
        (hF.diffContOnCl_ball hδU) (fun ζ hζ ↦ ?_) ?_
      · rw [frontier_ball _ hT0.ne'] at hζ
        have hζ1 : ‖ζ - c‖ = T := mem_sphere_iff_norm.mp hζ
        have hζ2 : ζ ∈ closedBall c T := sphere_subset_closedBall hζ
        refine (le_of_eq ?_).trans (hB ζ hζ2)
        rw [heq ζ (hδU hζ2), norm_mul, norm_mul, norm_prod, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_mirrored_sq hT0, hζ1, sub_sub_sub_cancel_right]
        simp
      · rw [closure_ball _ hT0.ne', mem_closedBall_iff_norm, hwR]
        linarith
    refine le_trans ?_ h1
    rw [heq w (hU (sphere_subset_closedBall hw)), norm_mul, norm_mul, norm_prod, norm_prod,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc κ ^ n * ∏ i, ‖w - p i‖ = ∏ i, κ * ‖w - p i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ hgain (hp i)
  by_contra hcon
  push_neg at hcon
  have hall (n : ℕ) : ∃ (p : Fin n → ℂ) (h : ℂ → ℂ), (∀ i, p i ∈ ball c R) ∧
      DifferentiableOn ℂ h U ∧ ∀ z ∈ U, G z = (∏ i, (z - p i)) * h z := by
    induction n with
    | zero => exact ⟨Fin.elim0, G, fun i ↦ i.elim0, hG, fun z _ ↦ by simp⟩
    | succ n ih =>
      obtain ⟨p, h, hp, hd, heq⟩ := ih
      obtain ⟨q, hq, hq0⟩ : ∃ q ∈ closedBall c R, h q = 0 := by
        by_contra hc
        push_neg at hc
        exact hcon n p h ⟨hp, hd, heq, hc⟩
      have hqb : q ∈ ball c R := by
        rcases (mem_closedBall.mp hq).lt_or_eq with h1 | h1
        · exact h1
        · exact absurd (by rw [heq q (hU hq), hq0, mul_zero]) (hs q h1)
      refine ⟨Fin.cons q p, dslope h q, fun i ↦ ?_,
        (Complex.differentiableOn_dslope (hUo.mem_nhds (hU hq))).mpr hd, fun z hz ↦ ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using hqb
        · simpa using hp j
      · have h1 := sub_smul_dslope h q z
        rw [hq0, sub_zero, smul_eq_mul] at h1
        rw [heq z hz, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← h1]
        ring
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B / ‖G w‖) hκ1
  obtain ⟨p, h, hp, hd, heq⟩ := hall m
  have h1 := hcard (fun i ↦ (mem_ball_iff_norm.mp (hp i)).le) hd heq
  rw [div_lt_iff₀ hGw] at hm
  linarith

/-- Power sums of the zeros as contour integrals. -/
theorem IsList.powerSum (hl : IsList G U c R p h) (hR : 0 < R) (hUo : IsOpen U)
    (hU : closedBall c R ⊆ U) (k : ℕ) :
    (∮ z in C(c, R), z ^ k * logDeriv G z) = 2 * π * Complex.I * ∑ i, p i ^ k := by
  have hsub : sphere c R ⊆ closedBall c R := sphere_subset_closedBall
  have hne (i : Fin n) {z : ℂ} (hz : z ∈ sphere c R) : z - p i ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball.mp (hl.mem i)
    rw [← h, mem_sphere.mp hz] at this
    exact lt_irrefl _ this
  have hlh : DifferentiableOn ℂ (logDeriv h) (closedBall c R) := by
    intro z hz
    have hzU := hUo.mem_nhds (hU hz)
    exact (((hl.diff.deriv hUo).differentiableAt hzU).div (hl.diff.differentiableAt hzU)
      (hl.ne z hz)).differentiableWithinAt
  have hlog {z : ℂ} (hz : z ∈ sphere c R) :
      z ^ k * logDeriv G z = (∑ i, (z - p i)⁻¹ • z ^ k) + z ^ k * logDeriv h z := by
    have hzU := hUo.mem_nhds (hU (hsub hz))
    have h1 : G =ᶠ[nhds z] fun z ↦ (∏ i, (z - p i)) * h z :=
      Filter.eventually_of_mem hzU hl.eq
    have h2 : logDeriv G z = logDeriv (fun z ↦ (∏ i, (z - p i)) * h z) z := by
      rw [logDeriv_apply, logDeriv_apply, h1.deriv_eq, h1.eq_of_nhds]
    rw [h2, logDeriv_mul z (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i hz) (hl.ne z (hsub hz))
      (by fun_prop) (hl.diff.differentiableAt hzU),
      logDeriv_prod (fun i _ ↦ hne i hz) fun i _ ↦ by fun_prop, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', smul_eq_mul]
    ring
  have hci (i : Fin n) : CircleIntegrable (fun z ↦ (z - p i)⁻¹ • z ^ k) c R :=
    ContinuousOn.circleIntegrable hR.le
      (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ hne i hz).smul
        (continuousOn_id.pow k))
  have hch : DifferentiableOn ℂ (fun z ↦ z ^ k * logDeriv h z) (closedBall c R) :=
    (differentiableOn_id.pow k).mul hlh
  rw [circleIntegral.integral_congr hR.le fun z hz ↦ hlog hz,
    circleIntegral.integral_add
      (CircleIntegrable.fun_sum _ fun i _ ↦ hci i)
      ((hch.continuousOn.mono hsub).circleIntegrable hR.le),
    circleIntegral.integral_fun_sum fun i _ ↦ hci i,
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
      hch.continuousOn (fun z hz ↦ hch.differentiableAt
        (closedBall_mem_nhds_of_mem hz.1)), add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (differentiableOn_id.pow k).circleIntegral_sub_inv_smul (hl.mem i)

end MMSE.Bounded
