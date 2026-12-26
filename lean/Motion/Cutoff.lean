import Motion.Tracer

/-! Cancellation after projection by a smooth cutoff. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι V : Type*} [Fintype ι] {A B J M : ℝ}

/-- A bounded defect of antisymmetry can be absorbed into the drift. -/
theorem symmetrize {p v d : ι → ℝ} {F : ι → ι → ℝ}
    (hd : ∀ i, |d i| ≤ B)
    (hf : ∀ i j, |F i j + F j i| ≤ J)
    (hb : ∀ i j, |p i - p j| * |F i j| ≤ A)
    (hv : ∀ i, v i = d i + ∑ j, F i j) :
    Forces A (B + Fintype.card ι * (J / 2)) p v := by
  refine ⟨fun i ↦ d i + ∑ j, (F i j + F j i) / 2,
    fun i j ↦ (F i j - F j i) / 2, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (abs_add_le _ _).trans
    apply add_le_add (hd i)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h : ∀ j, |(F i j + F j i) / 2| ≤ J / 2 := by
      intro j
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hf i j) (by norm_num)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)
  · intro i j
    dsimp only
    ring
  · intro i j
    dsimp only
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc]
    have hji := hb j i
    rw [abs_sub_comm] at hji
    have h := mul_le_mul_of_nonneg_left (abs_sub (F i j) (F j i)) (abs_nonneg (p i - p j))
    linarith [hb i j]
  · intro i
    dsimp only
    rw [hv, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (d i + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Project by a smooth real coordinate with gradient bounded by M and
gradient Lipschitz constant J. A zero gradient allows constant padding. -/
theorem project_force {p v : ι → ℝ} {z d : ι → V} {F : ι → ι → V}
    {L : ι → V →L[ℝ] ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hd : ∀ i, ‖d i‖ ≤ B) (hf : ∀ i j, F i j = -F j i)
    (hb : ∀ i j, ‖z i - z j‖ * ‖F i j‖ ≤ A)
    (hp : ∀ i j, |p i - p j| ≤ M * ‖z i - z j‖)
    (hL : ∀ i, ‖L i‖ ≤ M) (hL' : ∀ i j, ‖L i - L j‖ ≤ J * ‖z i - z j‖)
    (hv : ∀ i, v i = L i (d i + ∑ j, F i j)) :
    Forces (M ^ 2 * A) (M * B + Fintype.card ι * (J * A / 2)) p v := by
  have h (i) (w : V) : |L i w| ≤ M * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
  refine symmetrize (d := fun i ↦ L i (d i)) (F := fun i j ↦ L i (F i j)) ?_ ?_ ?_ ?_
  · intro i
    exact (h i _).trans (mul_le_mul_of_nonneg_left (hd i) hM)
  · intro i j
    dsimp only
    rw [hf j i, map_neg, ← sub_eq_add_neg, ← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
    exact ((L i - L j).le_opNorm _).trans (by
      apply (mul_le_mul_of_nonneg_right (hL' i j) (norm_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb i j) hJ)
  · intro i j
    apply (mul_le_mul (hp i j) (h i (F i j)) (abs_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left (hb i j) (sq_nonneg _)
  · intro i
    simp only [hv, map_add, map_sum]

end MMSE.Motion
