import Contour.Rigidity

noncomputable section
open MeasureTheory Metric Set Filter Real InnerProductSpace
open scoped Topology
namespace MMSE.Symm
local instance : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal

set_option backward.isDefEq.respectTransparency false

/-! # A second difference for a harmonic function of linear mean growth -/

variable {w z : ℂ} {R : ℝ} {u : ℂ → ℝ}

lemma scale_size (hR : 4*‖w‖ < R) (hz : z ∈ sphere (0:ℂ) R) :
    |poissonKernel 0 (2*w) z - 2*poissonKernel 0 w z + 1| ≤ 16*‖w‖^2 / R^2 := by
  have h : ‖z‖ = R := by simpa [mem_sphere] using hz
  have hR' : 0 < R := by linarith [norm_nonneg w]
  have h1 : R/2 ≤ ‖z-w‖ := by linarith [norm_sub_norm_le z w]
  have h2 : R/2 ≤ ‖z-2*w‖ := by
    have := norm_sub_norm_le z (2*w)
    rw [norm_mul,Complex.norm_ofNat] at this
    linarith
  have hn : z-w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hR') h1)
  have hp : z-2*w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hR') h2)
  have he : herglotzRieszKernel 0 (2*w) z - 2 * herglotzRieszKernel 0 w z + 1 =
      4*w^2 / ((z-w)*(z-2*w)) := by
    simp only [herglotzRieszKernel_def, sub_zero]
    field_simp
    ring
  have hv := Complex.abs_re_le_norm
    (herglotzRieszKernel 0 (2*w) z - 2 * herglotzRieszKernel 0 w z + 1)
  rw [Complex.add_re, Complex.sub_re, show (2 * herglotzRieszKernel 0 w z).re = 2 * (herglotzRieszKernel 0 w z).re by rw [two_mul, Complex.add_re, two_mul], Complex.one_re, he, norm_div,
    norm_mul, norm_pow, Complex.norm_ofNat,norm_mul] at hv
  rw [poissonKernel_eq_re_herglotzRieszKernel, poissonKernel_eq_re_herglotzRieszKernel]
  refine hv.trans ?_
  calc
    4*‖w‖^2 / (‖z-w‖*‖z-2*w‖) ≤ 4*‖w‖^2 / (R/2*(R/2)) := by gcongr
    _ = 16*‖w‖^2 / R^2 := by field_simp; ring

lemma scale_mean (hu : HarmonicOnNhd u univ) (hR : 4*‖w‖ < R) :
    circleAverage (fun z => (poissonKernel 0 (2*w) z - 2*poissonKernel 0 w z + 1) * u z) 0 R =
      u (2*w) - 2*u w + u 0 := by
  have hp : 0 < R := by linarith [norm_nonneg w]
  have h1 : ‖w‖ < R := by linarith [norm_nonneg w]
  have h2 : ‖2*w‖ < R := by rw [norm_mul,Complex.norm_ofNat]; linarith [norm_nonneg w]
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun z =>
    (hu z trivial).1.continuousAt
  have hi : CircleIntegrable u 0 R := hc.continuousOn.circleIntegrable hp.le
  have hA : CircleIntegrable (fun z => poissonKernel 0 (2*w) z * u z) 0 R :=
    ((kernel_cont h2).mul hc.continuousOn).circleIntegrable hp.le
  have hB : CircleIntegrable (fun z => poissonKernel 0 w z * u z) 0 R :=
    ((kernel_cont h1).mul hc.continuousOn).circleIntegrable hp.le
  have h3 : CircleIntegrable (fun z => (2:ℝ) • (poissonKernel 0 w z * u z)) 0 R := hB.const_fun_smul
  have he (z : ℂ) : (poissonKernel 0 (2*w) z - 2*poissonKernel 0 w z + 1) * u z =
      (poissonKernel 0 (2*w) z * u z + u z) - (2:ℝ) • (poissonKernel 0 w z * u z) := by
    rw [smul_eq_mul]; ring
  simp only [he]
  erw [circleAverage_fun_sub (hA.add hi) h3, circleAverage_add hA hi, circleAverage_fun_smul,
     poisson_average hu h2, poisson_average hu h1, HarmonicOnNhd.circleAverage_eq (hu.mono (subset_univ _)),
     smul_eq_mul]
  ring

lemma scale_bound (hu : HarmonicOnNhd u univ) (hR : 4*‖w‖ < R) :
    |u (2*w) - 2*u w + u 0| ≤ (16*‖w‖^2 / R^2) * circleAverage (fun z => |u z|) 0 R := by
  have h1 : ‖w‖ < R := by linarith [norm_nonneg w]
  have h2 : ‖2*w‖ < R := by rw [norm_mul,Complex.norm_ofNat]; linarith [norm_nonneg w]
  have hp : 0 < R := (norm_nonneg _).trans_lt h1
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun z =>
    (hu z trivial).1.continuousAt
  let G := fun z => (poissonKernel 0 (2*w) z - 2*poissonKernel 0 w z + 1) * u z
  have hi : CircleIntegrable G 0 R :=
    ((((kernel_cont h2).sub (continuousOn_const.mul (kernel_cont h1))).add continuousOn_const).mul
      hc.continuousOn).circleIntegrable hp.le
  have hj : CircleIntegrable (fun z => |u z|) 0 R :=
    (hc.continuousOn.circleIntegrable hp.le).abs
  have he : (16*‖w‖^2 / R^2) * circleAverage (fun z => |u z|) 0 R =
      circleAverage (fun z => (16*‖w‖^2 / R^2) • |u z|) 0 R := by
    rw [circleAverage_fun_smul, smul_eq_mul]
  rw [← scale_mean hu hR, he]
  refine abs_circleAverage_le_circleAverage_abs.trans
    (circleAverage_mono hi.abs hj.const_fun_smul ?_)
  intro z hz
  rw [abs_of_pos hp] at hz
  change |G z| ≤ _ • |u z|
  unfold G
  rw [abs_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (scale_size hR hz) (abs_nonneg _)

theorem scale_zero (hu : HarmonicOnNhd u univ) (w : ℂ)
    (h : ∃ B : ℝ, 0 < B ∧ ∀ R ≥ 1, circleAverage (fun z => |u z|) 0 R ≤ B * R) :
    u (2*w) - 2*u w + u 0 = 0 := by
  obtain ⟨B,_,hB⟩ := h
  have ht : Tendsto (fun R : ℝ => (16*‖w‖^2*B)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (4*‖w‖), eventually_ge_atTop 1] with R hR h1
  have hp : 0 < R := by linarith
  refine (scale_bound hu hR).trans ?_
  calc
    _ ≤ (16*‖w‖^2/R^2)*(B*R) := mul_le_mul_of_nonneg_left (hB R h1) (by positivity)
    _ = _ := by field_simp

end MMSE.Symm
