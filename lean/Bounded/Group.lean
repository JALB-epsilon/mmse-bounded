import Bounded.PointCloud
import Bounded.Balance

/-! The zeros of the Wronskian and of one solution interact in antisymmetric pairs, after
adding the velocities at each location. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

variable {A B : ℂ → ℂ → ℂ} {I U : Set ℂ} {κ : ℂ}

theorem Joint.mul (hA : Joint A I U) (hB : Joint B I U) : Joint (fun t z ↦ A t z * B t z) I U :=
  ⟨hA.cont.mul hB.cont, fun z hz ↦ (hA.time z hz).mul (hB.time z hz),
    fun t ht ↦ (hA.space t ht).mul (hB.space t ht)⟩

theorem Joint.sub (hA : Joint A I U) (hB : Joint B I U) : Joint (fun t z ↦ A t z - B t z) I U :=
  ⟨hA.cont.sub hB.cont, fun z hz ↦ (hA.time z hz).sub (hB.time z hz),
    fun t ht ↦ (hA.space t ht).sub (hB.space t ht)⟩

/-- The Wronskian in the space variable. -/
def wronskian (A B : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  deriv (A t) z * B t z - A t z * deriv (B t) z

theorem Joint.wronskian (hA : Joint A I U) (hB : Joint B I U) (hI : IsOpen I) (hU : IsOpen U) :
    Joint (wronskian A B) I U :=
  ((hA.deriv_space hI hU).mul hB).sub (hA.mul (hB.deriv_space hI hU))

/-- Evolution of the Wronskian of two solutions, multiplied by the first of them. -/
theorem wronskian_equation (hA : Heat A 0 κ I U) (hB : Heat B 0 κ I U) (hI : IsOpen I)
    (hU : IsOpen U) {t z : ℂ} (ht : t ∈ I) (hz : z ∈ U) :
    A t z * deriv (fun s ↦ wronskian A B s z) t =
      A t z * deriv (deriv (wronskian A B t)) z / 2 - deriv (A t) z * deriv (wronskian A B t) z +
        deriv (deriv (A t)) z * wronskian A B t z - -(2 * κ) * A t z * wronskian A B t z := by
  have hA1 := hA.deriv_space hI hU
  have hB1 := hB.deriv_space hI hU
  have hIt := hI.mem_nhds ht
  have dt {g : ℂ → ℂ → ℂ} (hg : Heat g 0 κ I U) : HasDerivAt (fun s ↦ g s z)
      (deriv (deriv (g t)) z / 2 + 0 * deriv (g t) z + κ * g t z) t := by
    rw [← hg.eq t ht z hz]
    exact ((hg.joint.time z hz).differentiableAt hIt).hasDerivAt
  have ds {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {w : ℂ} (hw : w ∈ U) :
      HasDerivAt f (deriv f w) w := (hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have a0 := hA.joint.space t ht
  have b0 := hB.joint.space t ht
  have a1 := a0.deriv hU
  have b1 := b0.deriv hU
  have a2 := a1.deriv hU
  have b2 := b1.deriv hU
  have e1 {w : ℂ} (hw : w ∈ U) : HasDerivAt (wronskian A B t)
      (deriv (deriv (A t)) w * B t w - A t w * deriv (deriv (B t)) w) w := by
    refine (((ds a1 hw).mul (ds b0 hw)).sub ((ds a0 hw).mul (ds b1 hw))).congr_deriv ?_
    ring
  have e2 : HasDerivAt (deriv (wronskian A B t))
      ((deriv (deriv (deriv (A t))) z * B t z + deriv (deriv (A t)) z * deriv (B t) z) -
        (deriv (A t) z * deriv (deriv (B t)) z + A t z * deriv (deriv (deriv (B t))) z)) z := by
    refine (((ds a2 hz).mul (ds b0 hz)).sub ((ds a0 hz).mul (ds b2 hz))).congr_of_eventuallyEq ?_
    exact eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (e1 hw).deriv
  have e3 : HasDerivAt (fun s ↦ wronskian A B s z) _ t :=
    ((dt hA1).mul (dt hB)).sub ((dt hA).mul (dt hB1))
  rw [e3.deriv, e2.deriv, (e1 hz).deriv]
  simp only [MMSE.Bounded.wronskian]
  ring

/-- The regular part of the logarithmic derivative at a listed point. -/
theorem IsList.regular_part {G h δ : ℂ → ℂ} {c w : ℂ} {R : ℝ} {n : ℕ} {y : Fin n → ℂ}
    (hl : IsList G U c R y h) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (hw : w ∈ closedBall c R) (hδ : AnalyticAt ℂ δ w)
    (hG : ∀ᶠ z in 𝓝 w, G z = (z - w) ^ (Finset.univ.filter fun i ↦ y i = w).card * δ z) :
    deriv δ w = ((∑ i, (w - y i)⁻¹) + logDeriv h w) * δ w := by
  classical
  have hwU := hUo.mem_nhds (hU hw)
  let P : ℂ → ℂ := fun z ↦ ∏ i ∈ Finset.univ.filter fun i ↦ ¬y i = w, (z - y i)
  have hP : DifferentiableAt ℂ P w := by
    simp only [P]; exact DifferentiableAt.fun_finset_prod fun i _ ↦ by fun_prop
  have hh := hl.diff.differentiableAt hwU
  have hne : ∀ i ∈ Finset.univ.filter fun i ↦ ¬y i = w, w - y i ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)
  have hP0 : P w ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hh0 := hl.ne w hw
  have hdiff := hδ.differentiableAt.hasDerivAt.sub (hP.hasDerivAt.mul hh.hasDerivAt)
  obtain ⟨h1, h2⟩ := value_deriv_zero hdiff (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hG, nhdsWithin_le_nhds hwU]
      with z hz e1 e2
    have e3 : (z - w) ^ (Finset.univ.filter fun i ↦ y i = w).card ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hz)
    refine sub_eq_zero.mpr (mul_left_cancel₀ e3 ?_)
    rw [← e1, hl.eq z e2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i ↦ y i = w,
      Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    simp only [P, Pi.mul_apply]
    ring)
  have h3 : δ w = P w * h w := sub_eq_zero.mp h1
  have h4 : logDeriv P w = ∑ i, (w - y i)⁻¹ := by
    simp only [P]
    rw [logDeriv_prod hne fun i _ ↦ by fun_prop, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : y i = w
    · simp [hi]
    · rw [if_pos hi, logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  rw [sub_eq_zero.mp h2, h3, ← h4, logDeriv_apply, logDeriv_apply]
  field_simp

/-- Total velocity at one location. -/
theorem group_velocity (hA : Heat A 0 κ I U) (hB : Heat B 0 κ I U) (hI : IsOpen I)
    (hU : IsOpen U) {t c w v u : ℂ} (ht : t ∈ I) {R R' : ℝ} {n n' : ℕ} {y : Fin n → ℂ}
    {y' : Fin n' → ℂ} {h h' : ℂ → ℂ} (hR : closedBall c R ⊆ U) (hR' : closedBall c R' ⊆ U)
    (hl : IsList (wronskian A B t) U c R y h) (hl' : IsList (A t) U c R' y' h')
    (hw : w ∈ closedBall c R) (hw' : w ∈ closedBall c R')
    (hD : Principal (wronskian A B) t w (Finset.univ.filter fun i ↦ y i = w).card v)
    (hA' : Principal A t w (Finset.univ.filter fun i ↦ y' i = w).card u) :
    ((Finset.univ.filter fun i ↦ y i = w).card : ℂ) * v +
      ((Finset.univ.filter fun i ↦ y' i = w).card : ℂ) * u =
    ((Finset.univ.filter fun i ↦ y i = w).card : ℂ) *
      (-((∑ i, (w - y i)⁻¹) + logDeriv h w) + ((∑ i, (w - y' i)⁻¹) + logDeriv h' w)) +
    ((Finset.univ.filter fun i ↦ y' i = w).card : ℂ) *
      (((∑ i, (w - y i)⁻¹) + logDeriv h w) - 3 * ((∑ i, (w - y' i)⁻¹) + logDeriv h' w)) := by
  obtain ⟨δ, e, hδ, he, hδ0, h1, h2, h3⟩ := hD
  obtain ⟨a, e', ha, he', ha0, k1, k2, k3⟩ := hA'
  have hwU := hU.mem_nhds (hR hw)
  have r1 := residue_wronskian ha hδ he ha0 hδ0 k1 h1 h2
    (eventually_of_mem hwU fun z hz ↦ wronskian_equation hA hB hI hU ht hz)
  have r2 := residue_heat (κ := κ) ha he' ha0 k1 k2
    (eventually_of_mem hwU fun z hz ↦ by simpa using hA.eq t ht z hz)
  have p1 := hl.regular_part hU hR hw hδ h1
  have p2 := hl'.regular_part hU hR' hw' ha k1
  rw [p1, p2, h3] at r1
  rw [p2, k3] at r2
  generalize (∑ i, (w - y i)⁻¹) + logDeriv h w = Q at r1 ⊢
  generalize (∑ i, (w - y' i)⁻¹) + logDeriv h' w = P at r1 r2 ⊢
  generalize ((Finset.univ.filter fun i ↦ y i = w).card : ℂ) = m at r1 ⊢
  generalize ((Finset.univ.filter fun i ↦ y' i = w).card : ℂ) = k at r1 r2 ⊢
  have q1 : -(k * u) = k * P := mul_right_cancel₀ ha0 (by linear_combination r2)
  have q2 : -(m * v) = (m - k) * Q + (2 * k - m) * P :=
    mul_right_cancel₀ (mul_ne_zero ha0 hδ0) (by linear_combination r1)
  linear_combination -q1 - q2

end MMSE.Bounded
