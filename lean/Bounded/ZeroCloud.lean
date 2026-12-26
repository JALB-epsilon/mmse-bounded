import Bounded.Exceptional
import Bounded.Cloud
import Motion.Local

/-! From a solution of the heat equation to a moving list of projected zeros. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

/-- A real coordinate with bounded gradient that vanishes outside a disc. -/
structure Coordinate (φ : ℂ → ℝ) (L : ℂ → ℂ →L[ℝ] ℝ) (c : ℂ) (ρ M J Φ : ℝ) : Prop where
  deriv : ∀ z, HasFDerivAt φ (L z) z
  norm_le : ∀ z, ‖L z‖ ≤ M
  lip : ∀ z w, ‖L z - L w‖ ≤ J * ‖z - w‖
  zero : ∀ z, ρ ≤ dist z c → φ z = 0 ∧ L z = 0
  bound : ∀ z, |φ z| ≤ Φ

theorem Coordinate.sub_le {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {c : ℂ} {ρ M J Φ : ℝ}
    (h : Coordinate φ L c ρ M J Φ) (z w : ℂ) : |φ z - φ w| ≤ M * ‖z - w‖ := by
  have := (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := φ) (f' := L) (C := M) (x := w) (y := z)
    (fun x _ ↦ (h.deriv x).hasFDerivWithinAt) (fun x _ ↦ h.norm_le x) (mem_univ _) (mem_univ _)
  rwa [Real.norm_eq_abs] at this

/-- Extend a list by a constant to a fixed length. -/
def pad {α : Type*} (N : ℕ) {n : ℕ} (e : α) (y : Fin n → α) (i : Fin N) : α :=
  if h : (i : ℕ) < n then y ⟨i, h⟩ else e

theorem sum_pad {α : Type*} {N n : ℕ} (hn : n ≤ N) (e : α) (y : Fin n → α) (ψ : α → ℝ) :
    ∑ i, ψ (pad N e y i) = N * ψ e + ∑ j, (ψ (y j) - ψ e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Fin.sum_univ_add]
  have h1 (i : Fin n) : pad (n + m) e y (Fin.castAdd m i) = y i := by simp [pad]
  have h2 (i : Fin m) : pad (n + m) e y (Fin.natAdd n i) = e := by simp [pad]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib]
  push_cast
  ring

variable {g : ℂ → ℂ → ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ t₀ t₁ M J Φ b : ℝ} {N : ℕ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}

/-- Two complete lists give the same projected points. -/
theorem sameList_pad {G : ℂ → ℂ} {R R' : ℝ} {n n' : ℕ} {p : Fin n → ℂ} {p' : Fin n' → ℂ}
    {h h' : ℂ → ℂ} (hφ : Coordinate φ L c ρ₁ M J Φ)
    (hl : IsList G (ball c ρ₂) c R p h) (hl' : IsList G (ball c ρ₂) c R' p' h')
    (hR : ρ₁ < R) (hR2 : R < ρ₂) (hR' : ρ₁ < R') (hR2' : R' < ρ₂) (hn : n ≤ N) (hn' : n' ≤ N) :
    SameList (pad N 0 fun i ↦ φ (p i)) (pad N 0 fun i ↦ φ (p' i)) := by
  intro ψ
  rw [sum_pad hn, sum_pad hn']
  congr 1
  have h0 {r : ℝ} (hr : ρ₁ < r) {z : ℂ} (hz : z ∉ closedBall c r) : ψ (φ z) - ψ 0 = 0 := by
    rw [(hφ.zero z (hr.le.trans (not_le.mp hz).le)).1, sub_self]
  rcases le_total R R' with hle | hle
  · exact (hl'.sum_eq hl isOpen_ball (closedBall_subset_ball hR2')
      (closedBall_subset_closedBall hle) (fun z ↦ ψ (φ z) - ψ 0) fun i hi ↦ h0 hR hi).symm
  · exact hl.sum_eq hl' isOpen_ball (closedBall_subset_ball hR2)
      (closedBall_subset_closedBall hle) (fun z ↦ ψ (φ z) - ψ 0) fun i hi ↦ h0 hR' hi

/-- The number of zeros in a circle is at most the number of factors, and the regular part
of a complete list is bounded away from its circle. -/
theorem Represented.list {G : ℂ → ℂ} (hG : Represented G c ρ₂ N b) {R ρ₃ : ℝ} (h13 : ρ₁ < ρ₃)
    (h3R : ρ₃ < R) (hR2 : R < ρ₂) (hs : ∀ z ∈ sphere c R, G z ≠ 0) :
    ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), n ≤ N ∧ IsList G (ball c ρ₂) c R p h ∧
      ∀ z, dist z c ≤ ρ₁ → ‖logDeriv h z‖ ≤ b + N / (ρ₃ - ρ₁) := by
  classical
  obtain ⟨m, q, k, hm, hk, heq, hne, hb⟩ := hG
  -- order the factors with the inner ones first
  let S := Finset.univ.filter fun i ↦ q i ∈ ball c R
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let p : Fin S.card → ℂ := fun i ↦ q (e i)
  let h : ℂ → ℂ := fun z ↦ (∏ i ∈ Finset.univ.filter fun i ↦ ¬q i ∈ ball c R, (z - q i)) * k z
  have hcard : S.card ≤ N := (Finset.card_filter_le _ _).trans (by simpa using hm)
  have hprod (z : ℂ) : ∏ i, (z - p i) = ∏ i ∈ S, (z - q i) := by
    rw [← Finset.prod_coe_sort S fun i ↦ z - q i]
    exact Fintype.prod_equiv e _ _ fun i ↦ rfl
  have hout {i : Fin m} (hi : i ∈ Finset.univ.filter fun i ↦ ¬q i ∈ ball c R) :
      R ≤ dist (q i) c := not_lt.mp (Finset.mem_filter.mp hi).2
  have hcb : closedBall c R ⊆ ball c ρ₂ := closedBall_subset_ball hR2
  have heq' : ∀ z ∈ ball c ρ₂, G z = (∏ i, (z - p i)) * h z := fun z hz ↦ by
    rw [heq z hz, hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      fun i ↦ q i ∈ ball c R, mul_assoc]
  have hh : DifferentiableOn ℂ h (ball c ρ₂) :=
    (DifferentiableOn.fun_finset_prod fun i _ ↦ by fun_prop).mul hk
  have hfac {z : ℂ} (hz : z ∈ closedBall c R) (hz' : z ∈ sphere c R → G z ≠ 0) :
      ∀ i ∈ Finset.univ.filter fun i ↦ ¬q i ∈ ball c R, z - q i ≠ 0 := by
    intro i hi h0
    have hzi := sub_eq_zero.mp h0
    have h1 := hout hi
    rw [← hzi] at h1
    refine hz' (le_antisymm hz h1) ?_
    rw [heq z (hcb hz), Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  refine ⟨S.card, p, h, hcard, ⟨fun i ↦ (Finset.mem_filter.mp (e i).2).2, hh, heq',
    fun z hz ↦ mul_ne_zero (Finset.prod_ne_zero_iff.mpr (hfac hz (hs z))) (hne z (hcb hz))⟩,
    fun z hz ↦ ?_⟩
  have hzR : z ∈ closedBall c R := by rw [mem_closedBall]; linarith
  have hzb := hcb hzR
  have hf := hfac hzR (hs z)
  have h1 : logDeriv h z = (∑ i ∈ Finset.univ.filter fun i ↦ ¬q i ∈ ball c R, (z - q i)⁻¹)
      + logDeriv k z := by
    simp only [h]
    rw [logDeriv_mul z (Finset.prod_ne_zero_iff.mpr hf) (hne z hzb) (by fun_prop)
      (hk.differentiableAt (isOpen_ball.mem_nhds hzb)), logDeriv_prod hf fun i _ ↦ by fun_prop]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  rw [h1, add_comm b]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hb z hzb))
  have h2 : ∀ i ∈ Finset.univ.filter fun i ↦ ¬q i ∈ ball c R,
      ‖(z - q i)⁻¹‖ ≤ 1 / (ρ₃ - ρ₁) := fun i hi ↦ by
    rw [norm_inv, ← one_div]
    refine one_div_le_one_div_of_le (by linarith) ?_
    have h3 := dist_triangle_left (q i) c z
    rw [← dist_eq_norm]
    linarith [hout hi]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have h4 : ((Finset.univ.filter fun i ↦ ¬q i ∈ ball c R).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simpa using hm)
  exact div_le_div_of_nonneg_right h4 (by linarith)

end MMSE.Bounded
