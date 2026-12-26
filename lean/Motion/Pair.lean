import Motion.Kernel

/-! Weighted cancellation of antisymmetric pair forces. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a A B : ℝ}

/-- Position list at one time. The force is allowed to have either sign. -/
def Forces (A B : ℝ) (p v : ι → ℝ) : Prop :=
  ∃ (d : ι → ℝ) (F : ι → ι → ℝ),
    (∀ i, |d i| ≤ B) ∧ (∀ i j, F i j = -F j i) ∧
    (∀ i j, |p i - p j| * |F i j| ≤ A) ∧
    (∀ i, v i = d i + ∑ j, F i j)

theorem Forces.neg {p v : ι → ℝ} (h : Forces A B p v) : Forces A B (-p) (-v) := by
  obtain ⟨d, F, hd, hf, hb, hv⟩ := h
  refine ⟨-d, fun i j ↦ -F i j, ?_, ?_, ?_, ?_⟩
  · simpa only [Pi.neg_apply, abs_neg]
  · intro i j
    exact congrArg Neg.neg (hf i j)
  · intro i j
    simpa only [Pi.neg_apply, neg_sub_neg, abs_neg, abs_sub_comm (p j) (p i)]
      using hb i j
  · intro i
    simp only [Pi.neg_apply, hv, neg_add, Finset.sum_neg_distrib]

def load (a : ℝ) (p : ι → ℝ) (s : ℝ) : ℝ := ∑ i, weight a (s - p i)

theorem load_nonneg (ha : 0 < a) (p : ι → ℝ) (s : ℝ) : 0 ≤ load a p s :=
  Finset.sum_nonneg fun _ _ ↦ (weight_pos ha _).le

theorem load_at_point (ha : 0 < a) (p : ι → ℝ) (i : ι) : 2 ≤ load a p (p i) := by
  have e : weight a (p i - p i) = 2 := by rw [sub_self, weight_zero ha]
  rw [← e]
  exact Finset.single_le_sum (f := fun j ↦ weight a (p i - p j))
    (fun j _ ↦ (weight_pos ha _).le) (Finset.mem_univ i)

theorem pair_symm (w : ι → ℝ) {F : ι → ι → ℝ} (hf : ∀ i j, F i j = -F j i) :
    (∑ i, ∑ j, (w i - w j) * F i j) = 2 * ∑ i, w i * ∑ j, F i j := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  have h : (∑ i, ∑ j, w j * F i j) = -∑ i, ∑ j, w i * F i j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf j i, mul_neg]
  rw [h]
  simp only [Finset.mul_sum, sub_neg_eq_add, two_mul, Finset.sum_add_distrib]

/-- The cancellation estimate is uniform in all spacings. -/
theorem Forces.cancel {p v : ι → ℝ} (h : Forces A B p v) (ha : 0 < a) (s : ℝ) :
    |∑ i, weight a (s - p i) * v i| ≤
      (A / (4 * a) * load a p s + B) * load a p s := by
  obtain ⟨d, F, hd, hf, hb, hv⟩ := h
  let w := fun i ↦ weight a (s - p i)
  have hw (i) : 0 < w i := weight_pos ha _
  have hp (i j) : |(w i - w j) * F i j| ≤ A / (2 * a) * w i * w j := by
    rw [abs_mul]
    have hi := hw i
    have hj := hw j
    calc
      _ ≤ |p i - p j| / (2 * a) * w i * w j * |F i j| :=
        mul_le_mul_of_nonneg_right (weight_diff ha _ _ _) (abs_nonneg _)
      _ = (|p i - p j| * |F i j|) / (2 * a) * w i * w j := by ring
      _ ≤ _ := by gcongr; exact hb i j
  have hi : |2 * ∑ i, w i * ∑ j, F i j| ≤ A / (2 * a) * load a p s * load a p s := by
    rw [← pair_symm w hf]
    calc
      _ ≤ ∑ i, ∑ j, |(w i - w j) * F i j| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, A / (2 * a) * w i * w j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, load, w]
  have he : |∑ i, w i * d i| ≤ B * load a p s := by
    rw [mul_comm, load, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hw i)]
    exact mul_le_mul_of_nonneg_left (hd i) (hw i).le
  change |∑ i, w i * v i| ≤ _
  simp only [hv, mul_add, Finset.sum_add_distrib]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
  apply (abs_add_le _ _).trans
  have hr : A / (2 * a) = 2 * (A / (4 * a)) := by ring
  rw [hr] at hi
  linarith

theorem Forces.speed {p v : ι → ℝ} (h : Forces A B p v) (ha : 0 < a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {s : ℝ} (hl : load a p s ≤ 1) :
    |∑ i, weight a (s - p i) * v i| ≤ A / (4 * a) + B := by
  apply (h.cancel ha s).trans
  have hn := load_nonneg ha p s
  apply (mul_le_of_le_one_right (by positivity) hl).trans
  exact add_le_add_left (mul_le_of_le_one_right (by positivity) hl) _

end MMSE.Motion
