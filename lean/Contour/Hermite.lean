import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial
open scoped ComplexConjugate

/-! # The leftmost zero of each probabilists' Hermite polynomial -/
noncomputable section
namespace MMSE.Symm

def H (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)
def zeros (n : ℕ) : Finset ℂ := (H n).roots.toFinset

lemma monic (n : ℕ) : (H n).Monic := (hermite_monic n).map _

lemma degree (n : ℕ) : (H n).natDegree = n :=
  ((hermite_monic n).natDegree_map _).trans natDegree_hermite

@[simp] lemma H_zero : H 0 = 1 := by simp [H]

lemma H_step (n : ℕ) : H (n+1) = X * H n - derivative (H n) := by
  simp only [H, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]

lemma H_deriv (n : ℕ) : derivative (H (n+1)) = (n+1:ℂ[X]) * H n := by
  induction n with
  | zero => simp [H_step]
  | succ n ih =>
    rw [H_step (n+1), map_sub, derivative_mul, derivative_X, one_mul, ih, derivative_mul,
      map_add, derivative_natCast, derivative_one, add_zero, zero_mul, zero_add, H_step n, Nat.cast_succ]
    ring

lemma H_eval (n : ℕ) (x : ℂ) : (H (n+1)).eval x = x * (H n).eval x - (derivative (H n)).eval x := by
  rw [H_step, eval_sub, eval_mul, eval_X]

lemma H_deriv_eval (n : ℕ) (x : ℂ) :
    (derivative (H (n+1))).eval x = (n+1:ℂ) * (H n).eval x := by
  rw [H_deriv, eval_mul, eval_add, eval_one, eval_natCast]

lemma mem_zeros {n : ℕ} {x : ℂ} : x ∈ zeros n ↔ (H n).eval x = 0 := by
  rw [zeros, Multiset.mem_toFinset, mem_roots (monic n).ne_zero, IsRoot.def]

lemma simple {n : ℕ} {x : ℂ} (hx : (H n).eval x = 0) : (derivative (H n)).eval x ≠ 0 := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
    rw [H_deriv_eval]
    intro h
    have he := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.succ_ne_zero n))
    rw [H_eval, he, mul_zero, zero_sub, neg_eq_zero] at hx
    exact ih he hx

lemma noDup (n : ℕ) : (H n).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot (monic n).ne_zero]
  exact fun h => simple h.1 h.2

lemma zeros_card (n : ℕ) : (zeros n).card = n := by
  rw [zeros, Multiset.toFinset_card_of_nodup (noDup n),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, degree]

private lemma signed_product (n : ℕ) (z : ℂ) (hz : z.im ≠ 0) :
    0 < z.im * (((H (n+1)).eval z) * conj ((H n).eval z)).im := by
  induction n with
  | zero => simpa [H_step] using mul_self_pos.mpr hz
  | succ n ih =>
    rw [H_eval (n+1), H_deriv_eval, sub_mul, mul_assoc, Complex.mul_conj, mul_assoc]
    have h1 : ((H n).eval z * conj ((H (n+1)).eval z)).im =
        - ((H (n+1)).eval z * conj ((H n).eval z)).im := by
      rw [← Complex.conj_im, map_mul, starRingEnd_self_apply, mul_comm]
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.natCast_re, Complex.natCast_im, h1]
    have hp := mul_pos (by positivity : 0 < (n:ℝ)+1) ih
    have hq := mul_nonneg (sq_nonneg z.im) (Complex.normSq_nonneg ((H (n+1)).eval z))
    linarith

lemma real {n : ℕ} {z : ℂ} (hz : z ∈ zeros n) : z.im = 0 := by
  rw [mem_zeros] at hz
  cases n with
  | zero => simp at hz
  | succ n =>
    by_contra hi
    have h := signed_product n z hi
    simp [hz] at h

lemma re_inj {n : ℕ} {x y : ℂ} (hx : x ∈ zeros n) (hy : y ∈ zeros n)
    (h : x.re = y.re) : x = y :=
  Complex.ext h ((real hx).trans (real hy).symm)

lemma farther {n : ℕ} {z : ℂ} (hz : z ∈ zeros n) :
    ∃ w ∈ zeros (n+1), w.re < z.re := by
  have h1 : (derivative (H (n+1))).eval z = 0 := by rw [H_deriv_eval, mem_zeros.mp hz, mul_zero]
  have h2 : (H (n+1)).eval z ≠ 0 := fun h => simple h h1
  have hh := (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero h2
  rw [h1, zero_div, Finset.sum_multiset_map_count] at hh
  have sum := congrArg Complex.re hh
  rw [Complex.zero_re, Complex.re_sum] at sum
  by_contra! hn
  apply ne_of_lt _ sum.symm
  apply Finset.sum_neg
  · intro w hw
    have hw' : w ∈ zeros (n+1) := hw
    have hzw : z.re < w.re := lt_of_le_of_ne (hn w hw') fun h => h2
      ((Complex.ext h ((real hz).trans (real hw').symm)).symm ▸ mem_zeros.mp hw')
    rw [nsmul_eq_mul, Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, Complex.natCast_re,
      one_div, Complex.inv_re, Complex.sub_re]
    have hwc := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hw)
    have hne : z - w ≠ 0 := sub_ne_zero.mpr fun h => hzw.ne (congrArg Complex.re h)
    exact mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hne))
  · change (zeros (n+1)).Nonempty
    rw [← Finset.card_pos, zeros_card]
    exact Nat.succ_pos _

lemma left_of {m n : ℕ} {z : ℂ} (hn : n < m) (hz : z ∈ zeros n) :
    ∃ w ∈ zeros m, w.re < z.re := by
  induction m, hn using Nat.le_induction with
  | base => exact farther hz
  | succ m _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    obtain ⟨v,hv,hv'⟩ := farther hw
    exact ⟨v,hv,hv'.trans h⟩

lemma dominant {m n : ℕ} (hn : n < m) :
    ∃ z ∈ zeros m, (∀ w ∈ zeros m, w ≠ z → z.re < w.re) ∧
      (∀ w ∈ zeros n, z.re < w.re) := by
  have hm : (zeros m).Nonempty := by
    rw [← Finset.card_pos, zeros_card]
    exact lt_of_le_of_lt (Nat.zero_le _) hn
  obtain ⟨z,hz,h⟩ := (zeros m).exists_min_image Complex.re hm
  refine ⟨z,hz,fun w hw he => lt_of_le_of_ne (h w hw)
    (fun he' => he (re_inj hw hz he'.symm)), fun w hw => ?_⟩
  obtain ⟨v,hv,hle⟩ := left_of hn hw
  exact (h v hv).trans_lt hle

end MMSE.Symm
