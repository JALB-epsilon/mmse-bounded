import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic

/-! The number of distinct points in a list, read from the determinants of its power sums. -/

open Finset Polynomial Matrix

namespace MMSE.Bounded

variable {N d : ℕ}

/-- The matrix of power sums of a list. -/
noncomputable def powerMatrix (d : ℕ) (p : Fin N → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ∑ l, p l ^ ((i : ℕ) + j)

theorem eval_eq_sum_fin {V : ℂ[X]} (hV : V.natDegree < d) (x : ℂ) :
    V.eval x = ∑ j : Fin d, V.coeff j * x ^ (j : ℕ) := by
  rw [eval_eq_sum_range' hV, Finset.sum_range]

theorem sum_eval_mul_eval (p : Fin N → ℂ) {V R : ℂ[X]} (hV : V.natDegree < d)
    (hR : R.natDegree < d) :
    ∑ l, R.eval (p l) * V.eval (p l) =
      ∑ i : Fin d, R.coeff i * (powerMatrix d p *ᵥ fun j ↦ V.coeff j) i := by
  simp only [mulVec, dotProduct, powerMatrix, Matrix.of_apply, eval_eq_sum_fin hV,
    eval_eq_sum_fin hR, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_add]
  ring

/-- With fewer than `d` distinct points the determinant is zero. -/
theorem det_powerMatrix_eq_zero (p : Fin N → ℂ) (h : (univ.image p).card < d) :
    (powerMatrix d p).det = 0 := by
  classical
  set V : ℂ[X] := ∏ q ∈ univ.image p, (X - C q) with hV
  have hdeg : V.natDegree = (univ.image p).card := by
    rw [hV, natDegree_prod_of_monic _ _ fun q _ ↦ monic_X_sub_C q]; simp
  have hmonic : V.Monic := monic_prod_of_monic _ _ fun q _ ↦ monic_X_sub_C q
  have hlt : V.natDegree < d := hdeg ▸ h
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j ↦ V.coeff j, fun h0 ↦ ?_, ?_⟩
  · have h1 := congrFun h0 ⟨V.natDegree, hlt⟩
    simp only [Pi.zero_apply] at h1
    exact one_ne_zero (hmonic.coeff_natDegree.symm.trans h1)
  · ext i
    have hroot (l : Fin N) : V.eval (p l) = 0 := by
      rw [hV, eval_prod]
      exact Finset.prod_eq_zero (mem_image_of_mem p (mem_univ l)) (by simp)
    have h1 := sum_eval_mul_eval p (V := V) (R := X ^ (i : ℕ)) hlt (by simp)
    simp only [hroot, mul_zero, Finset.sum_const_zero, coeff_X_pow] at h1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [if_neg (fun h ↦ hji (Fin.ext h)), zero_mul]) (by simp)] at h1
    simpa using h1.symm

/-- With exactly `d` distinct points the determinant is not zero. -/
theorem det_powerMatrix_ne_zero (p : Fin N → ℂ) (h : (univ.image p).card = d) :
    (powerMatrix d p).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (funext fun i : Fin 0 ↦ i.elim0) hv0
    · exact hd
  set V : ℂ[X] := ∑ j : Fin d, monomial (j : ℕ) (v j) with hV
  have hcoeff (j : Fin d) : V.coeff j = v j := by
    rw [hV, finset_sum_coeff, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [coeff_monomial, if_neg fun h ↦ hij (Fin.ext h)]) (by simp), coeff_monomial, if_pos rfl]
  have hVd : V.natDegree < d := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) fun j _ ↦ ?_)
      (Nat.sub_lt hd one_pos)
    exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt j.2)
  -- the polynomial vanishes at every point of the list
  have hroot : ∀ q ∈ univ.image p, V.eval q = 0 := by
    intro q hq
    set R : ℂ[X] := ∏ x ∈ (univ.image p).erase q, (X - C x) with hR
    have hRd : R.natDegree < d := by
      rw [hR, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      rw [card_erase_of_mem hq, h]
      exact Nat.sub_lt hd one_pos
    have h1 := sum_eval_mul_eval p hVd hRd
    simp only [hcoeff] at h1
    rw [hv] at h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
    have h2 : ∑ l, R.eval (p l) * V.eval (p l)
        = ((univ.filter fun l ↦ p l = q).card : ℂ) * (R.eval q * V.eval q) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · rw [hl]
      · have : R.eval (p l) = 0 := by
          rw [hR, eval_prod]
          exact Finset.prod_eq_zero (mem_erase.mpr ⟨hl, mem_image_of_mem p (mem_univ l)⟩)
            (by simp)
        rw [this, zero_mul]
    rw [h2] at h1
    have h3 : R.eval q ≠ 0 := by
      rw [hR, eval_prod, Finset.prod_ne_zero_iff]
      intro x hx
      simpa [sub_eq_zero] using (mem_erase.mp hx).1.symm
    have h4 : ((univ.filter fun l ↦ p l = q).card : ℂ) ≠ 0 := by
      obtain ⟨l, -, hl⟩ := mem_image.mp hq
      exact_mod_cast (card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, hl⟩⟩).ne'
    simpa [h3, h4] using h1
  have hV0 : V = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' V _ hroot (h ▸ hVd)
  exact hv0 (funext fun j ↦ by rw [← hcoeff j, hV0]; simp)

end MMSE.Bounded
