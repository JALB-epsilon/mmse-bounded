import Contour.Jensen

noncomputable section
open MeasureTheory Metric Set Filter Real InnerProductSpace
open scoped Topology
namespace MMSE.Symm
local instance : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal

set_option backward.isDefEq.respectTransparency false
variable {w z : ℂ} {R : ℝ} {u : ℂ → ℝ}

/-! # Paired Poisson kernels cancel the linear term -/

lemma kernel_size (hR : 2*‖w‖ < R) (hz : z ∈ sphere (0:ℂ) R) :
    |poissonKernel 0 w z + poissonKernel 0 (-w) z - 2| ≤ 16*‖w‖^2 / R^2 := by
  have h : ‖z‖ = R := by simpa [mem_sphere] using hz
  have hR' : 0 < R := by linarith [norm_nonneg w]
  have h1 : R/2 ≤ ‖z-w‖ := by linarith [norm_sub_norm_le z w]
  have h2 : R/2 ≤ ‖z+w‖ := by
    have := norm_sub_norm_le z (-w)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hn : z-w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hR') h1)
  have hp : z+w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hR') h2)
  have he : herglotzRieszKernel 0 w z + herglotzRieszKernel 0 (-w) z - 2 =
      4*w^2 / ((z-w)*(z+w)) := by
    simp only [herglotzRieszKernel_def, sub_zero, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp
    ring
  have hv := Complex.abs_re_le_norm (herglotzRieszKernel 0 w z + herglotzRieszKernel 0 (-w) z - 2)
  rw [Complex.sub_re, Complex.add_re, show (2:ℂ).re = 2 by norm_num, he, norm_div, norm_mul, norm_pow,
    Complex.norm_ofNat,norm_mul] at hv
  rw [poissonKernel_eq_re_herglotzRieszKernel, poissonKernel_eq_re_herglotzRieszKernel]
  refine hv.trans ?_
  calc
    4*‖w‖^2 / (‖z-w‖*‖z+w‖) ≤ 4*‖w‖^2 / (R/2*(R/2)) := by gcongr
    _ = 16*‖w‖^2 / R^2 := by field_simp; ring

lemma kernel_cont (hR : ‖w‖ < R) : ContinuousOn (poissonKernel 0 w) (sphere 0 R) := by
  unfold poissonKernel
  simp only [sub_zero]
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (sphere_disjoint_ball.ne_of_mem hz (by simpa [mem_ball] using hR))))

lemma poisson_average (hu : HarmonicOnNhd u univ) (hw : ‖w‖ < R) :
    circleAverage (fun z => poissonKernel 0 w z * u z) 0 R = u w := by
  obtain ⟨F,hF,rfl⟩ := hu.exists_analyticOnNhd_univ_re_eq
  have hf : Differentiable ℂ F := fun z => (hF z trivial).differentiableAt
  have he : poissonKernel 0 w • F = fun z => (poissonKernel 0 w z : ℂ) * F z :=
    funext fun z => Complex.real_smul
  have hc : CircleIntegrable (poissonKernel 0 w • F) 0 R := by
    apply ContinuousOn.circleIntegrable ((norm_nonneg _).trans hw.le)
    rw [he]
    exact (Complex.continuous_ofReal.comp_continuousOn (kernel_cont hw)).mul
      hf.continuous.continuousOn
  have h := Complex.reCLM.circleAverage_comp_comm hc
  rw [hf.diffContOnCl.circleAverage_poissonKernel_smul
    (show w ∈ ball (0:ℂ) R by simpa [mem_ball] using hw)] at h
  rw [he] at h
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using h

lemma pair_mean (hu : HarmonicOnNhd u univ) (hR : 2*‖w‖ < R) :
    circleAverage (fun z => (poissonKernel 0 w z + poissonKernel 0 (-w) z - 2) * u z) 0 R =
      u w + u (-w) - 2*u 0 := by
  have hp : 0 < R := by linarith [norm_nonneg w]
  have h1 : ‖w‖ < R := by linarith [norm_nonneg w]
  have h2 : ‖-w‖ < R := by simpa using h1
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun z =>
    (hu z trivial).1.continuousAt
  have hi : CircleIntegrable u 0 R := hc.continuousOn.circleIntegrable hp.le
  have h3 : CircleIntegrable (fun z => (2:ℝ) * u z) 0 R := hi.const_fun_smul
  have hh : circleAverage (fun z => (2:ℝ) * u z) 0 R = 2*u 0 := by
    change circleAverage (fun z => (2:ℝ) • u z) 0 R = _
    rw [circleAverage_fun_smul, HarmonicOnNhd.circleAverage_eq (hu.mono (subset_univ _)), smul_eq_mul]
  have he : ∀ z, (poissonKernel 0 w z + poissonKernel 0 (-w) z - 2) * u z =
      (poissonKernel 0 w z * u z + poissonKernel 0 (-w) z * u z) - 2*u z :=
    fun _ => by ring
  have hA : CircleIntegrable (fun z => poissonKernel 0 w z * u z) 0 R :=
    ((kernel_cont h1).mul hc.continuousOn).circleIntegrable hp.le
  have hB : CircleIntegrable (fun z => poissonKernel 0 (-w) z * u z) 0 R :=
    ((kernel_cont h2).mul hc.continuousOn).circleIntegrable hp.le
  simp only [he]
  erw [circleAverage_fun_sub (hA.add hB) h3, circleAverage_add hA hB, hh,
    poisson_average hu h1, poisson_average hu h2]

end MMSE.Symm
