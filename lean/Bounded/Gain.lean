import Bounded.Mirror

/-! Size of `gain p z` on the boundary of a rectangle with small discs removed. -/

noncomputable section
open Set Real

namespace MMSE.Bounded

variable {p q z : ℂ} {X B r s w δ : ℝ}

theorem normSq_sub (z p : ℂ) :
    Complex.normSq (z - p) = (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

theorem gain_left (hp : 0 < p.re) (hδ : 0 < δ) (hδp : δ ≤ p.re / 2) (hz : z.re = δ) :
    gain p z ≤ 8 * δ / p.re := by
  have h : p.re ^ 2 / 4 ≤ Complex.normSq (z - p) := by
    rw [normSq_sub, hz]; nlinarith [sq_nonneg (z.im - p.im)]
  rw [gain, hz]
  calc _ ≤ 2 * δ * p.re / (p.re ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = _ := by field_simp; ring

theorem gain_right (hX : 0 < X) (hp : 0 < p.re) (hpX : p.re ≤ X / 20)
    (hz : z.re = 19 / 20 * X) : gain p z ≤ 19 / 8 * p.re / X := by
  have h : (9 / 10 * X) ^ 2 ≤ Complex.normSq (z - p) := by
    rw [normSq_sub, hz]; nlinarith [sq_nonneg (z.im - p.im)]
  rw [gain, hz]
  calc _ ≤ 2 * (19 / 20 * X) * p.re / (9 / 10 * X) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = 190 / 81 * p.re / X := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hX.le

theorem gain_far (hp : 0 < p.re) (hz0 : 0 < z.re) (hz : z.re ≤ X) (hw : 0 < w)
    (h : w ≤ |z.im - p.im|) : gain p z ≤ 2 * X * p.re / w ^ 2 := by
  have h1 : w ^ 2 ≤ Complex.normSq (z - p) := by
    have h2 := pow_le_pow_left₀ hw.le h 2
    rw [sq_abs] at h2
    rw [normSq_sub]; linarith [sq_nonneg (z.re - p.re)]
  rw [gain]
  calc _ ≤ 2 * z.re * p.re / w ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    _ ≤ _ := by gcongr

theorem re_le_of_circle (hB : 1 ≤ B) (hr : 0 < r) (hq : q.re = B * r)
    (hz : dist z q = r / 8) : z.re ≤ 9 / 8 * (B * r) := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (z - q))
  rw [← dist_eq_norm, hz, Complex.sub_re, hq] at h
  nlinarith

theorem gain_self (hB : 1 ≤ B) (hr : 0 < r) (hq : q.re = B * r) (hz : dist z q = r / 8) :
    gain q z ≤ 144 * B ^ 2 := by
  have h1 := re_le_of_circle hB hr hq hz
  have h2 : Complex.normSq (z - q) = (r / 8) ^ 2 := by
    rw [← Complex.sq_norm, ← dist_eq_norm, hz]
  have hb : 0 < B * r := by positivity
  rw [gain, h2, hq, div_le_iff₀ (by positivity)]
  calc 2 * z.re * (B * r) ≤ 2 * (9 / 8 * (B * r)) * (B * r) := by gcongr
    _ = _ := by ring

theorem gain_other (hB : 1 ≤ B) (hr : 0 < r) (hs : 0 < s) (hq : q.re = B * r)
    (hp : p.re = B * s) (hz : dist z q = r / 8)
    (hsep : s + r < |p.im - q.im|) :
    gain p z ≤ 3 * B ^ 2 * (r * s / (p.im - q.im) ^ 2) := by
  have h1 := re_le_of_circle hB hr hq hz
  have him : |z.im - q.im| ≤ r / 8 := by
    have h := Complex.abs_im_le_norm (z - q)
    rwa [← dist_eq_norm, hz, Complex.sub_im] at h
  have hΔ : 0 < |p.im - q.im| := by linarith
  have h2 : 7 / 8 * |p.im - q.im| ≤ |z.im - p.im| := by
    have h3 : |p.im - q.im| ≤ |z.im - p.im| + |z.im - q.im| := by
      rw [abs_sub_comm z.im p.im]; exact abs_sub_le _ _ _
    linarith
  have h4 : 49 / 64 * (p.im - q.im) ^ 2 ≤ Complex.normSq (z - p) := by
    have h5 := pow_le_pow_left₀ (by positivity) h2 2
    rw [sq_abs, mul_pow, sq_abs] at h5
    rw [normSq_sub]; nlinarith [sq_nonneg (z.re - p.re)]
  have hsq : 0 < (p.im - q.im) ^ 2 := by rw [← sq_abs]; positivity
  have hB0 : 0 < B := by linarith
  rw [gain, hp]
  calc _ ≤ 2 * (9 / 8 * (B * r)) * (B * s) / (49 / 64 * (p.im - q.im) ^ 2) := by gcongr
    _ = 144 / 49 * (B ^ 2 * (r * s / (p.im - q.im) ^ 2)) := by field_simp; ring
    _ ≤ 3 * (B ^ 2 * (r * s / (p.im - q.im) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end MMSE.Bounded
