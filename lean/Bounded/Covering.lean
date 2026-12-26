import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The total length of the intervals on which a bounded increasing function
grows in proportion to their length. -/

noncomputable section
open MeasureTheory Set

namespace MMSE.Bounded

variable {ι : Type*}

/-- Disjoint intervals inside `[m, M]` have total length at most `M - m`. -/
theorem sum_length_le (s : Finset ι) {a b : ι → ℝ} {m M : ℝ} (hmM : m ≤ M)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (a i) (b i))
    (hs : ∀ i ∈ s, Ioo (a i) (b i) ⊆ Icc m M) :
    ∑ i ∈ s, (b i - a i) ≤ M - m := by
  have h : volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤ volume (Icc m M) :=
    measure_mono (iUnion₂_subset hs)
  rw [measure_biUnion_finset hd fun i _ ↦ measurableSet_Ioo, Real.volume_Icc] at h
  simp only [Real.volume_Ioo] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ sub_nonneg.mpr (hab i hi)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hmM)).mp h

/-- The increments of a bounded increasing function over disjoint intervals. -/
theorem sum_increment_le (s : Finset ι) {a b : ι → ℝ} {m M : ℝ} {W : ℝ → ℝ}
    (hW : Monotone W) (hm : ∀ t, m ≤ W t) (hM : ∀ t, W t ≤ M)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ Icc (a i) (b i)) :
    ∑ i ∈ s, (W (b i) - W (a i)) ≤ M - m := by
  refine sum_length_le s ((hm 0).trans (hM 0)) (fun i hi ↦ hW (hab i hi)) ?_
    fun i _ x hx ↦ ⟨(hm _).trans hx.1.le, hx.2.le.trans (hM _)⟩
  intro i hi j hj hij
  have h : Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := hd hi hj hij
  have hai : a i ∈ Icc (a i) (b i) := ⟨le_rfl, hab i hi⟩
  have haj : a j ∈ Icc (a j) (b j) := ⟨le_rfl, hab j hj⟩
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  rcases le_total (a i) (a j) with hle | hle
  · have hlt : b i < a j := by
      by_contra hc
      exact Set.disjoint_left.mp h ⟨hle, not_lt.mp hc⟩ haj
    exact absurd (hx.2.trans_le (hW hlt.le)) (not_lt.mpr hx'.1.le)
  · have hlt : b j < a i := by
      by_contra hc
      exact Set.disjoint_left.mp h hai ⟨hle, not_lt.mp hc⟩
    exact absurd (hx'.2.trans_le (hW hlt.le)) (not_lt.mpr hx.1.le)

/-- Disjoint intervals on whose enlargements `W` grows by at least `c` times
their length have total length at most `10 * B / c` times the oscillation of `W`. -/
theorem covering_sum (s : Finset ι) {l d t : ι → ℝ} {B c m M : ℝ} {W : ℝ → ℝ}
    (hB : 0 < B) (hc : 0 < c) (hd0 : ∀ i ∈ s, 0 ≤ d i)
    (hJ : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (l i) (l i + d i))
    (hsub : ∀ i ∈ s, Ioo (l i) (l i + d i) ⊆ Icc (t i - B * d i) (t i + B * d i))
    (hW : Monotone W) (hm : ∀ t, m ≤ W t) (hM : ∀ t, W t ≤ M)
    (hinc : ∀ i ∈ s, c * d i ≤ W (t i + B * d i) - W (t i - B * d i)) :
    ∑ i ∈ s, d i ≤ 10 * B / c * (M - m) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.sum_empty]
    have := (hm 0).trans (hM 0)
    exact mul_nonneg (by positivity) (by linarith)
  haveI : Nonempty ι := ⟨i₀⟩
  let K : ι → Set ℝ := fun i ↦ Icc (t i - B * d i) (t i + B * d i)
  obtain ⟨u, hus, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    K (s : Set ι) d 2 one_lt_two hd0 (∑ i ∈ s, d i)
    (fun a ha ↦ Finset.single_le_sum hd0 ha)
    (fun a ha ↦ nonempty_Icc.mpr (by
      have := mul_nonneg hB.le (hd0 a ha)
      linarith))
  choose! f hf using hcov
  let u' := s.filter (· ∈ u)
  have hu' (b : ι) (hb : b ∈ u') : b ∈ s ∧ b ∈ u := Finset.mem_filter.mp hb
  have hmap : ∀ a ∈ s, f a ∈ u' := fun a ha ↦
    Finset.mem_filter.mpr ⟨hus (hf a ha).1, (hf a ha).1⟩
  have hgroup (b : ι) (hb : b ∈ u') : ∑ a ∈ s with f a = b, d a ≤ 10 * B * d b := by
    have hdb := hd0 b (hu' b hb).1
    have hBd := mul_nonneg hB.le hdb
    have h := sum_length_le (s.filter fun a ↦ f a = b) (a := l) (b := fun a ↦ l a + d a)
      (m := t b - 5 * B * d b) (M := t b + 5 * B * d b) (by linarith)
      (fun a ha ↦ by linarith [hd0 a (Finset.mem_filter.mp ha).1])
      (hJ.subset fun a ha ↦ (Finset.mem_filter.mp ha).1) (fun a ha x hx ↦ by
        obtain ⟨has, hab⟩ := Finset.mem_filter.mp ha
        obtain ⟨-, ⟨y, hy, hy'⟩, hle⟩ := hf a has
        rw [hab] at hy' hle
        have hx' := hsub a has hx
        have h2 : B * d a ≤ B * (2 * d b) := mul_le_mul_of_nonneg_left hle hB.le
        simp only [K, mem_Icc] at hy hy' hx' ⊢
        constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2, hx'.1, hx'.2])
    simp only [add_sub_cancel_left] at h
    linarith
  have hsel : ∑ b ∈ u', c * d b ≤ M - m :=
    (Finset.sum_le_sum fun b hb ↦ hinc b (hu' b hb).1).trans
      (sum_increment_le u' hW hm hM (fun b hb ↦ by
        have := mul_nonneg hB.le (hd0 b (hu' b hb).1)
        linarith) (hud.subset fun b hb ↦ (hu' b hb).2))
  calc ∑ i ∈ s, d i = ∑ b ∈ u', ∑ a ∈ s with f a = b, d a :=
        (Finset.sum_fiberwise_of_maps_to hmap d).symm
    _ ≤ ∑ b ∈ u', 10 * B * d b := Finset.sum_le_sum hgroup
    _ = 10 * B / c * ∑ b ∈ u', c * d b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        field_simp
    _ ≤ 10 * B / c * (M - m) := mul_le_mul_of_nonneg_left hsel (by positivity)

end MMSE.Bounded
