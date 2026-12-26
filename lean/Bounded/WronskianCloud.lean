import Bounded.Group
import Bounded.Light
import Bounded.Path
import Bounded.Opposite

/-! Displacement of a zero of a sum of two solutions, from the zeros of the Wronskian and of
one of the solutions. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

theorem sum_count {n : ℕ} (y : Fin n → ℂ) (S : Finset ℂ) (hS : ∀ i, y i ∈ S) (Ψ : ℂ → ℝ) :
    ∑ i, Ψ (y i) = ∑ w ∈ S, ((Finset.univ.filter fun i ↦ y i = w).card : ℝ) * Ψ w := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := y) fun i _ ↦ hS i]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul]

theorem sum_pad_mul {N n : ℕ} (hn : n ≤ N) (F : ℝ → ℝ) (p v : Fin n → ℝ) :
    ∑ i, F (pad N 0 p i) * pad N 0 v i = ∑ j, F (p j) * v j := by
  rw [← sum_pad_zero hn fun j ↦ F (p j) * v j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pad]
  split_ifs <;> simp

/-- Forces of the combined list. All functions are evaluated at one time. -/
theorem combined_forces {N n n' : ℕ} (hn : n ≤ N) (hn' : n' ≤ N) {y : Fin n → ℂ}
    {y' : Fin n' → ℂ} {H H' V V' : ℂ → ℂ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {c : ℂ}
    {ρ M J Φ B α : ℝ} (hφ : Coordinate φ L c ρ M J Φ) (hJ : 0 ≤ J) (hα : 0 < α)
    (hB : ∀ w, dist w c ≤ ρ → ‖H w‖ ≤ B) (hB' : ∀ w, dist w c ≤ ρ → ‖H' w‖ ≤ B) (hB0 : 0 ≤ B)
    (hV : ∀ w, dist w c ≤ ρ →
      ((Finset.univ.filter fun i ↦ y i = w).card : ℂ) * V w +
        ((Finset.univ.filter fun i ↦ y' i = w).card : ℂ) * V' w =
      ((Finset.univ.filter fun i ↦ y i = w).card : ℂ) *
        (-((∑ i, (w - y i)⁻¹) + H w) + ((∑ i, (w - y' i)⁻¹) + H' w)) +
      ((Finset.univ.filter fun i ↦ y' i = w).card : ℂ) *
        (((∑ i, (w - y i)⁻¹) + H w) - 3 * ((∑ i, (w - y' i)⁻¹) + H' w)))
    {s : ℝ} (hs : load α (Sum.elim (pad N 0 fun i ↦ φ (y i)) (pad N 0 fun i ↦ φ (y' i))) s ≤ 1) :
    -((3 * M ^ 2 / (4 * α) + (4 * M * B + 3 * N * J)) *
      load α (Sum.elim (pad N 0 fun i ↦ φ (y i)) (pad N 0 fun i ↦ φ (y' i))) s) ≤
      ∑ i, weight α (s - Sum.elim (pad N 0 fun i ↦ φ (y i)) (pad N 0 fun i ↦ φ (y' i)) i) *
        Sum.elim (pad N 0 fun i ↦ L (y i) (V (y i))) (pad N 0 fun i ↦ L (y' i) (V' (y' i))) i := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  set x : Fin N ⊕ Fin N → ℝ := Sum.elim (pad N 0 fun i ↦ φ (y i)) (pad N 0 fun i ↦ φ (y' i))
  let e : ℂ := c + ((|ρ| : ℝ) : ℂ)
  have he : φ e = 0 ∧ L e = 0 := hφ.zero _ (by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    exact le_abs_self _)
  let z : Fin N ⊕ Fin N → ℂ := Sum.elim (pad N e y) (pad N e y')
  let P : ℂ → ℂ := fun w ↦ if dist w c ≤ ρ then -H w + H' w else 0
  let Q : ℂ → ℂ := fun w ↦ if dist w c ≤ ρ then H w - 3 * H' w else 0
  let d : Fin N ⊕ Fin N → ℂ := Sum.elim (pad N 0 fun i ↦ P (y i)) (pad N 0 fun i ↦ Q (y' i))
  let F : Fin N ⊕ Fin N → Fin N ⊕ Fin N → ℂ := Sum.elim
    (fun i ↦ Sum.elim (fun j ↦ pad N 0 (fun i' ↦ pad N 0 (fun j' ↦ -(y i' - y j')⁻¹) j) i)
      fun j ↦ pad N 0 (fun i' ↦ pad N 0 (fun j' ↦ (y i' - y' j')⁻¹) j) i)
    (fun i ↦ Sum.elim (fun j ↦ pad N 0 (fun i' ↦ pad N 0 (fun j' ↦ (y' i' - y j')⁻¹) j) i)
      fun j ↦ pad N 0 (fun i' ↦ pad N 0 (fun j' ↦ -(3 * (y' i' - y' j')⁻¹)) j) i)
  let v : Fin N ⊕ Fin N → ℝ := fun i ↦ L (z i) (d i + ∑ j, F i j)
  -- the pair forces
  have hF : ∀ i j, F i j = -F j i := by
    have h1 (p q : ℂ) : (p - q)⁻¹ = -(q - p)⁻¹ := by rw [← neg_sub, inv_neg]
    rintro (i | i) (j | j) <;> simp only [F, Sum.elim_inl, Sum.elim_inr, pad] <;> split_ifs <;>
      try simp only [neg_zero, neg_neg]
    · rw [h1, neg_neg]
    · exact h1 _ _
    · exact h1 _ _
    · rw [h1]; ring
  have hFb : ∀ i j, ‖z i - z j‖ * ‖F i j‖ ≤ 3 := by
    have h1 (p : ℂ) : ‖p‖ * ‖p⁻¹‖ ≤ 1 := by rw [norm_inv]; exact mul_inv_le_one
    rintro (i | i) (j | j) <;> simp only [F, z, Sum.elim_inl, Sum.elim_inr, pad] <;>
      split_ifs <;> try simp
    · have := h1 (y ⟨i, by assumption⟩ - y ⟨j, by assumption⟩)
      rw [norm_inv] at this; linarith
    · have := h1 (y ⟨i, by assumption⟩ - y' ⟨j, by assumption⟩)
      rw [norm_inv] at this; linarith
    · have := h1 (y' ⟨i, by assumption⟩ - y ⟨j, by assumption⟩)
      rw [norm_inv] at this; linarith
    · have := h1 (y' ⟨i, by assumption⟩ - y' ⟨j, by assumption⟩)
      rw [norm_inv] at this; linarith
  have hd : ∀ i, ‖d i‖ ≤ 4 * B := by
    have hP (w : ℂ) : ‖P w‖ ≤ 4 * B := by
      simp only [P]
      split_ifs with h
      · refine (norm_add_le _ _).trans ?_
        rw [norm_neg]; linarith [hB w h, hB' w h]
      · simpa using hB0
    have hQ (w : ℂ) : ‖Q w‖ ≤ 4 * B := by
      simp only [Q]
      split_ifs with h
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_ofNat]; linarith [hB w h, hB' w h]
      · simpa using hB0
    rintro (i | i) <;> simp only [d, Sum.elim_inl, Sum.elim_inr, pad] <;> split_ifs
    · exact hP _
    · simpa using hB0
    · exact hQ _
    · simpa using hB0
  have hx : ∀ i, x i = φ (z i) := by
    rintro (i | i) <;> simp only [x, z, Sum.elim_inl, Sum.elim_inr, pad] <;> split_ifs
    · rfl
    · exact he.1.symm
    · rfl
    · exact he.1.symm
  have hf := (project_force (p := x) (z := z) (d := d) (F := F) (L := fun i ↦ L (z i))
    (v := v) (A := 3) (M := M) (J := J) hM hJ hd hF hFb
    (fun i j ↦ by rw [hx, hx]; exact hφ.sub_le _ _) (fun i ↦ hφ.norm_le _)
    (fun i j ↦ hφ.lip _ _) fun i ↦ rfl).control hα (by positivity) s hs
  have hcard : (Fintype.card (Fin N ⊕ Fin N) : ℝ) = 2 * N := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  rw [hcard] at hf
  refine le_trans (le_of_eq ?_) (hf.trans (le_of_eq ?_))
  · ring
  -- the sums agree at each location
  let U : ℂ → ℂ := fun w ↦ P w - ∑ j, (w - y j)⁻¹ + ∑ j, (w - y' j)⁻¹
  let U' : ℂ → ℂ := fun w ↦ Q w + ∑ j, (w - y j)⁻¹ - 3 * ∑ j, (w - y' j)⁻¹
  have hvl (i : Fin N) : v (Sum.inl i) = pad N 0 (fun i ↦ L (y i) (U (y i))) i := by
    simp only [v, z, d, Sum.elim_inl, Fintype.sum_sum_type, F, Sum.elim_inr, pad]
    by_cases hi : (i : ℕ) < n
    · simp only [dif_pos hi]
      have h1 := sum_pad_zero hn fun j' ↦ -(y ⟨i, hi⟩ - y j')⁻¹
      have h2 := sum_pad_zero hn' fun j' ↦ (y ⟨i, hi⟩ - y' j')⁻¹
      simp only [pad] at h1 h2
      rw [h1, h2, Finset.sum_neg_distrib]
      congr 1
      simp only [U]
      ring
    · simp only [dif_neg hi, he.2]
      rfl
  have hvr (i : Fin N) : v (Sum.inr i) = pad N 0 (fun i ↦ L (y' i) (U' (y' i))) i := by
    simp only [v, z, d, Sum.elim_inl, Fintype.sum_sum_type, F, Sum.elim_inr, pad]
    by_cases hi : (i : ℕ) < n'
    · simp only [dif_pos hi]
      have h1 := sum_pad_zero hn fun j' ↦ (y' ⟨i, hi⟩ - y j')⁻¹
      have h2 := sum_pad_zero hn' fun j' ↦ -(3 * (y' ⟨i, hi⟩ - y' j')⁻¹)
      simp only [pad] at h1 h2
      rw [h1, h2, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 1
      simp only [U']
      ring
    · simp only [dif_neg hi, he.2]
      rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hvl, hvr, x, Sum.elim_inl, Sum.elim_inr]
  rw [sum_pad_mul hn (fun x ↦ weight α (s - x)), sum_pad_mul hn' (fun x ↦ weight α (s - x)),
    sum_pad_mul hn (fun x ↦ weight α (s - x)), sum_pad_mul hn' (fun x ↦ weight α (s - x))]
  let S := Finset.univ.image y ∪ Finset.univ.image y'
  have hS (i : Fin n) : y i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem y (by simp))
  have hS' (i : Fin n') : y' i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem y' (by simp))
  rw [sum_count y S hS fun w ↦ weight α (s - φ w) * L w (U w),
    sum_count y' S hS' fun w ↦ weight α (s - φ w) * L w (U' w),
    sum_count y S hS fun w ↦ weight α (s - φ w) * L w (V w),
    sum_count y' S hS' fun w ↦ weight α (s - φ w) * L w (V' w), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : dist w c ≤ ρ
  · have h1 := hV w hw
    generalize (Finset.univ.filter fun i ↦ y i = w).card = m at h1 ⊢
    generalize (Finset.univ.filter fun i ↦ y' i = w).card = k at h1 ⊢
    have h2 : (m : ℝ) * L w (U w) + k * L w (U' w) = m * L w (V w) + k * L w (V' w) := by
      have h3 (r : ℕ) (u : ℂ) : (r : ℝ) * L w u = L w (r * u) := by
        rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]
      simp only [h3, ← map_add]
      congr 1
      rw [h1]
      simp only [U, U', P, Q, if_pos hw]
      ring
    linear_combination weight α (s - φ w) * h2
  · have h1 := (hφ.zero w (not_le.mp hw).le).2
    simp [h1]

end MMSE.Bounded
