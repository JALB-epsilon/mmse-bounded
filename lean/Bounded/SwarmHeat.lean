import Bounded.Swarm
import Bounded.HeatCloud
import Bounded.Transfer
import Bounded.Light

/-! The projected zeros of a solution without drift, and what they say about the function. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

variable {G : ℂ → ℂ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {N : ℕ} {R₁ B K J Φ : ℝ} {y : Fin N → ℝ}

/-- `y` lists the projections of the zeros of `G` near the disc of radius `2 R₁`. -/
def Listed (G : ℂ → ℂ) (φ : ℂ → ℝ) (R₁ B : ℝ) {N : ℕ} (y : Fin N → ℝ) : Prop :=
  ∃ (R : ℝ) (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), n ≤ N ∧ 2 * R₁ < R ∧ R < 3 * R₁ ∧
    IsList G (ball 0 (3 * R₁)) 0 R p h ∧ y = pad N 0 (fun i ↦ φ (p i)) ∧
    ∀ z, dist z 0 ≤ 2 * R₁ → ‖logDeriv h z‖ ≤ B

/-- The projected zeros move by pair forces. -/
theorem Heat.exists_swarm {g : ℂ → ℂ → ℂ} {a₀ : ℂ} {b S₀ S₁ : ℝ} (hg : Heat g 0 a₀ univ univ)
    (hR : 0 < R₁) (hb : 0 ≤ b) (hrep : ∀ t ∈ Icc S₀ S₁, Represented (g t) 0 (3 * R₁) N b)
    (hφ : Coordinate φ L 0 (2 * R₁) K J Φ) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hB : b + 2 * N / R₁ = B) :
    ∃ y : ℝ → Fin N → ℝ, Swarm (K ^ 2) (K * B + N * (J / 2)) Φ y S₀ S₁ ∧
      ∀ t ∈ Icc S₀ S₁, Listed (g t) φ R₁ B (y t) := by
  have hB' : b + 2 * N / (3 * R₁ - 2 * R₁) = B := by
    rw [← hB, show 3 * R₁ - 2 * R₁ = R₁ by ring]
  obtain ⟨y, E, hE, hc, hbd, hd, hl⟩ := (hg.mono subset_rfl (subset_univ _)).exists_cloud
    (t₀ := S₀) (t₁ := S₁) isOpen_univ (fun _ _ ↦ trivial) (by positivity)
    (by linarith : 2 * R₁ < 3 * R₁) hb hrep hφ
  rw [hB'] at hd hl
  refine ⟨y, ⟨hc, hbd, E, hE, fun t ht hn ↦ ?_⟩, hd⟩
  obtain ⟨q, z, d, F, hq, hz, hdb, hF, hFb, hv, -⟩ := hl t ht hn
  refine ⟨q, _, hq, hv, ?_⟩
  have h1 := project_force (p := q t) (z := z) (d := d) (F := F) (L := fun i ↦ L (z i))
    (B := B) (A := 1) (M := K) (J := J) (v := fun i ↦ L (z i) (d i + ∑ j, F i j) - L (z i) 0)
    hK hJ hdb hF hFb (fun i j ↦ by rw [hz, hz]; exact hφ.sub_le _ _) (fun i ↦ hφ.norm_le _)
    (fun i j ↦ hφ.lip _ _) (fun i ↦ by simp)
  rwa [Fintype.card_fin, mul_one, mul_one] at h1

theorem push_nonneg {a r x₀ q : ℝ} (ha : 0 < a) (hr : 0 < r) : 0 ≤ push a r x₀ q := by
  unfold push
  split_ifs
  · have : 0 ≤ log (1 + r / a) := log_nonneg (by have : 0 ≤ r / a := by positivity
                                                 linarith)
    positivity
  · positivity

/-- The number of points near a place. -/
theorem near_card {n n₀ : ℕ} (q : Fin n → ℝ) {α r x₀ s : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : ∑ i, push α r x₀ (q i) ≤ s) (hn₀ : s < 4 * α * log (1 + r / α) * (n₀ + 1)) :
    (Finset.univ.filter fun i ↦ |q i - x₀| ≤ r).card ≤ n₀ := by
  set T := Finset.univ.filter fun i ↦ |q i - x₀| ≤ r with hT
  by_contra! hcon
  have hlog : 0 < log (1 + r / α) := log_pos (by
    have : 0 < r / α := by positivity
    linarith)
  have h1 : ∑ i ∈ T, push α r x₀ (q i) ≤ s :=
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ push_nonneg hα hr).trans hs
  have h2 : ∑ i ∈ T, push α r x₀ (q i) = T.card * (4 * α * log (1 + r / α)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun i hi ↦ if_pos (Finset.mem_filter.mp hi).2
  have h3 : (n₀ : ℝ) + 1 ≤ T.card := by exact_mod_cast hcon
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * α * log (1 + r / α) by positivity)
  linarith

/-- The inverse distance to a zero whose projection is not near. -/
theorem far_inv (hφ : Coordinate φ L 0 (2 * R₁) K J Φ) (hK : 0 < K) {α r x₀ : ℝ} {z p : ℂ}
    (hα : 0 < α) (hαr : α ≤ r) (hz : φ z = z.re) (hzx : |z.re - x₀| ≤ r / 2)
    (hp : ¬|φ p - x₀| ≤ r) :
    z - p ≠ 0 ∧ ‖(z - p)⁻¹‖ ≤ 2 * K * (3 / (4 * α * r)) * push α r x₀ (φ p) := by
  have hr : 0 < r := by linarith
  have hi' : r < |φ p - x₀| := not_le.mp hp
  have h7 : push α r x₀ (φ p) = 8 * α * r / (α + 5 * |φ p - x₀|) := if_neg hp
  rw [h7]
  set q := |φ p - x₀| with hq
  have hq0 : 0 < q := hr.trans hi'
  have h3 := hφ.sub_le z p
  rw [hz] at h3
  have h4 : q ≤ |z.re - φ p| + |z.re - x₀| := by
    rw [hq, show φ p - x₀ = (z.re - x₀) - (z.re - φ p) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have h5 : q / 2 ≤ K * ‖z - p‖ := by linarith
  have h6 : 0 < ‖z - p‖ := by
    by_contra! hcon
    have : K * ‖z - p‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le hcon
    linarith
  refine ⟨norm_pos_iff.mp h6, ?_⟩
  have h8 : 8 * α * r / (6 * q) ≤ 8 * α * r / (α + 5 * q) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc ‖(z - p)⁻¹‖ = ‖z - p‖⁻¹ := norm_inv _
    _ ≤ (q / (2 * K))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [div_le_iff₀ (by positivity)]; linarith
    _ = 2 * K * (3 / (4 * α * r)) * (8 * α * r / (6 * q)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)

/-- Splitting off the factors with a given property. -/
theorem split_factors {n : ℕ} {p : Fin n → ℂ} {k : ℂ → ℂ} {U : Set ℂ} {B' D : ℝ}
    (hU : IsOpen U) (P : Fin n → Prop) [DecidablePred P] (hd : DifferentiableOn ℂ k U)
    (heq : ∀ z ∈ U, G z = (∏ i, (z - p i)) * k z) (hk0 : ∀ z ∈ U, k z ≠ 0)
    (hkb : ∀ z ∈ U, ‖logDeriv k z‖ ≤ B') (hfar : ∀ z ∈ U, ∀ i, ¬P i → z - p i ≠ 0)
    (hsum : ∀ z ∈ U, ∑ i ∈ Finset.univ.filter fun i ↦ ¬P i, ‖(z - p i)⁻¹‖ ≤ D) :
    ∃ (q : Fin (Finset.univ.filter P).card → ℂ) (h : ℂ → ℂ), DifferentiableOn ℂ h U ∧
      (∀ z ∈ U, G z = (∏ i, (z - q i)) * h z) ∧ (∀ z ∈ U, h z ≠ 0) ∧
      ∀ z ∈ U, ‖logDeriv h z‖ ≤ D + B' := by
  let T := Finset.univ.filter P
  let T' := Finset.univ.filter fun i ↦ ¬P i
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hf {z : ℂ} (hz : z ∈ U) : ∀ i ∈ T', z - p i ≠ 0 := fun i hi ↦
    hfar z hz i (Finset.mem_filter.mp hi).2
  refine ⟨fun i ↦ p (e i), fun z ↦ (∏ i ∈ T', (z - p i)) * k z,
    (DifferentiableOn.fun_finset_prod fun i _ ↦ by fun_prop).mul hd, fun z hz ↦ ?_,
    fun z hz ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr (hf hz)) (hk0 z hz), fun z hz ↦ ?_⟩
  · have hprod : ∏ i, (z - p (e i)) = ∏ i ∈ T, (z - p i) := by
      rw [← Finset.prod_coe_sort T fun i ↦ z - p i]
      exact Fintype.prod_equiv e _ _ fun i ↦ rfl
    dsimp only
    rw [heq z hz, hprod, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]
  · rw [logDeriv_mul z (Finset.prod_ne_zero_iff.mpr (hf hz)) (hk0 z hz) (by fun_prop)
      (hd.differentiableAt (hU.mem_nhds hz)), logDeriv_prod (hf hz) fun i _ ↦ by fun_prop]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans (hsum z hz))) (hkb z hz))
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]

/-- Few projected zeros near a place give few zeros in a disc over that place. -/
theorem Listed.nearby (h : Listed G φ R₁ B y) (hφ : Coordinate φ L 0 (2 * R₁) K J Φ)
    (hK : 0 < K) (hφr : ∀ z ∈ closedBall (0 : ℂ) R₁, φ z = z.re) {α r x₀ s ρ : ℝ} {w : ℂ}
    (hα : 0 < α) (hαr : α ≤ r) (hs : ∑ i, push α r x₀ (y i) ≤ s)
    (hw : ∀ z ∈ ball w ρ, ‖z‖ ≤ R₁ ∧ |z.re - x₀| ≤ r / 2) {n₀ : ℕ}
    (hn₀ : s < 4 * α * log (1 + r / α) * (n₀ + 1)) :
    Represented G w ρ n₀ (2 * K * (3 / (4 * α * r)) * s + B) := by
  obtain ⟨R, n, p, k, hn, hR1, hR2, hl, hy, hk⟩ := h
  have hr : 0 < r := by linarith
  have hs' : ∑ i, push α r x₀ (φ (p i)) ≤ s := by
    rw [hy] at hs
    exact (sum_le_pad (ψ := fun x ↦ push α r x₀ x) hn 0 (fun i ↦ φ (p i))
      fun x ↦ push_nonneg hα hr).trans hs
  have hin {z : ℂ} (hz : z ∈ ball w ρ) : z ∈ closedBall (0 : ℂ) R ∧ z ∈ ball (0 : ℂ) (3 * R₁) ∧
      ‖z‖ ≤ 2 * R₁ := by
    have h1 := (hw z hz).1
    have h2 := norm_nonneg z
    refine ⟨?_, ?_, by linarith⟩
    · rw [mem_closedBall_zero_iff]; linarith
    · rw [mem_ball_zero_iff]; linarith
  have hfar {z : ℂ} (hz : z ∈ ball w ρ) {i : Fin n} (hi : ¬|φ (p i) - x₀| ≤ r) :=
    far_inv hφ hK hα hαr (hφr z (mem_closedBall_zero_iff.mpr (hw z hz).1)) (hw z hz).2 hi
  obtain ⟨q, h, h1, h2, h3, h4⟩ := split_factors (G := G) (p := p) (k := k) (B' := B)
    (D := 2 * K * (3 / (4 * α * r)) * s) isOpen_ball (fun i ↦ |φ (p i) - x₀| ≤ r)
    (hl.diff.mono fun z hz ↦ (hin hz).2.1) (fun z hz ↦ hl.eq z (hin hz).2.1)
    (fun z hz ↦ hl.ne z (hin hz).1) (fun z hz ↦ hk z (by rw [dist_zero_right]; exact (hin hz).2.2))
    (fun z hz i hi ↦ (hfar hz hi).1) fun z hz ↦ by
      refine (Finset.sum_le_sum fun i hi ↦ (hfar hz (Finset.mem_filter.mp hi).2).2).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun i ↦
        push_nonneg hα hr).trans hs') (by positivity)
  exact ⟨_, q, h, near_card (fun i ↦ φ (p i)) hα hr hs' hn₀, h1, h2, h3, h4⟩

end MMSE.Bounded
