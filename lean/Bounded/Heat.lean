import Bounded.Branch
import Mathlib.Analysis.Analytic.Order

/-! Zeros of solutions of the heat equation with drift. At a regular time every zero is
simple, and its velocity is a sum of pair interactions and a regular part. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I U : Set ℂ} {c t₀ : ℂ} {R : ℝ}

theorem Joint.swap (hg : Joint g I U) : Joint (fun z t ↦ g t z) U I :=
  ⟨hg.cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩, hg.space, hg.time⟩

theorem Joint.deriv_time (hg : Joint g I U) (hI : IsOpen I) (hU : IsOpen U) :
    Joint (fun t z ↦ deriv (fun s ↦ g s z) t) I U :=
  (hg.swap.deriv_space hU hI).swap

/-- The two derivatives commute. -/
theorem Joint.deriv_comm (hg : Joint g I U) (hI : IsOpen I) (hU : IsOpen U) {t z : ℂ}
    (ht : t ∈ I) (hz : z ∈ U) :
    deriv (fun s ↦ deriv (g s) z) t = deriv (fun w ↦ deriv (fun s ↦ g s w) t) z := by
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  obtain ⟨ρ, hρ, hρI⟩ := nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds ht)
  have hsU : sphere z ε ⊆ U := sphere_subset_closedBall.trans hεU
  have hne : ∀ ζ ∈ sphere z ε, (ζ - z) ^ 2 ≠ 0 := fun ζ hζ ↦ by
    refine pow_ne_zero 2 (norm_pos_iff.mp ?_)
    rw [mem_sphere_iff_norm.mp hζ]; exact hε
  have h1 := hasDerivAt_circleIntegral (φ := fun s ζ ↦ ((ζ - z) ^ 2)⁻¹ • g s ζ) hρ hε.le
    (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun q hq ↦ hne q.2 hq.2)
      (hg.cont.mono (prod_mono hρI hsU)))
    (fun ζ hζ ↦ ((hg.time ζ (hsU hζ)).mono (ball_subset_closedBall.trans hρI)).const_smul
      ((ζ - z) ^ 2)⁻¹)
  have h2 := h1.const_smul ((2 * π * Complex.I : ℂ)⁻¹)
  have h3 : (fun s ↦ deriv (g s) z) =ᶠ[𝓝 t]
      ((2 * π * Complex.I : ℂ)⁻¹ • fun s ↦ ∮ ζ in C(z, ε), ((ζ - z) ^ 2)⁻¹ • g s ζ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hεU
      (hg.space s hs) (mem_ball_self hε)).symm
  rw [(h2.congr_of_eventuallyEq h3).deriv,
    ← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hεU
      ((hg.deriv_time hI hU).space t ht) (mem_ball_self hε)]
  congr 1
  refine circleIntegral.integral_congr hε.le fun ζ hζ ↦ ?_
  exact deriv_fun_const_smul _ ((hg.time ζ (hsU hζ)).differentiableAt (hI.mem_nhds ht))

/-- A solution of the heat equation with drift `a` and a zero order term. -/
structure Heat (g : ℂ → ℂ → ℂ) (a a₀ : ℂ) (I U : Set ℂ) : Prop where
  joint : Joint g I U
  eq : ∀ t ∈ I, ∀ z ∈ U, deriv (fun s ↦ g s z) t =
    deriv (deriv (g t)) z / 2 + a * deriv (g t) z + a₀ * g t z

variable {a a₀ : ℂ}

theorem Heat.deriv_space (hg : Heat g a a₀ I U) (hI : IsOpen I) (hU : IsOpen U) :
    Heat (fun t z ↦ deriv (g t) z) a a₀ I U := by
  refine ⟨hg.joint.deriv_space hI hU, fun t ht z hz ↦ ?_⟩
  rw [hg.joint.deriv_comm hI hU ht hz]
  have h0 := (hg.joint.space t ht)
  have h1 := h0.deriv hU
  have h2 := h1.deriv hU
  have hzU := hU.mem_nhds hz
  have h3 : (fun w ↦ deriv (fun s ↦ g s w) t) =ᶠ[𝓝 z]
      fun w ↦ deriv (deriv (g t)) w / 2 + a * deriv (g t) w + a₀ * g t w :=
    eventually_of_mem hzU fun w hw ↦ hg.eq t ht w hw
  rw [h3.deriv_eq]
  exact ((((h2.differentiableAt hzU).hasDerivAt.div_const 2).add
    ((h1.differentiableAt hzU).hasDerivAt.const_mul a)).add
      ((h0.differentiableAt hzU).hasDerivAt.const_mul a₀)).deriv

theorem Heat.iterate (hg : Heat g a a₀ I U) (hI : IsOpen I) (hU : IsOpen U) (n : ℕ) :
    Heat (fun t z ↦ iteratedDeriv n (g t) z) a a₀ I U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv_space hI hU

/-- Derivatives at a zero that is repeated `m` times. -/
theorem IsList.iteratedDeriv_const {G h : ℂ → ℂ} {y b : ℂ} {ε : ℝ} {m : ℕ}
    (hl : IsList G U y ε (fun _ : Fin m ↦ b) h) (hU : IsOpen U) (hεU : closedBall y ε ⊆ U)
    (hb : b ∈ ball y ε) : (∀ i < m, iteratedDeriv i G b = 0) ∧ iteratedDeriv m G b ≠ 0 := by
  have hbU : U ∈ 𝓝 b := hU.mem_nhds (hεU (ball_subset_closedBall hb))
  have heq : ∀ᶠ z in 𝓝 b, G z = (z - b) ^ m • h z := eventually_of_mem hbU fun z hz ↦ by
    rw [hl.eq z hz]; simp
  have hh : AnalyticAt ℂ h b := hl.diff.analyticAt hbU
  have hG : AnalyticAt ℂ G b :=
    (((analyticAt_id.sub analyticAt_const).pow m).smul hh).congr (heq.mono fun _ h ↦ h.symm)
  have hord : analyticOrderAt G b = m :=
    hG.analyticOrderAt_eq_natCast.mpr ⟨h, hh, hl.ne b (ball_subset_closedBall hb), heq⟩
  have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG (n := m)).mp hord.ge
  refine ⟨h1, fun h0 ↦ ?_⟩
  have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt G b :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG).mpr fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h0
  rw [hord] at h2
  have h3 := ENat.coe_le_coe.mp h2
  omega

/-- At a regular time each zero is simple and moves with an explicit velocity. -/
theorem Heat.exists_motion (hg : Heat g a a₀ I U) (hI : IsOpen I) (hUo : IsOpen U)
    (hR : 0 < R) (hU : closedBall c R ⊆ U) (ht₀ : t₀ ∈ I) (hs : ∀ z ∈ sphere c R, g t₀ z ≠ 0)
    (hreg : ∀ᶠ t in 𝓝 t₀, distinctZeros g c R t = distinctZeros g c R t₀) {y : ℂ}
    (hy : y ∈ closedBall c R) (hy0 : g t₀ y = 0) :
    deriv (g t₀) y ≠ 0 ∧ ∃ (ε : ℝ) (b : ℂ → ℂ), 0 < ε ∧ b t₀ = y ∧
      HasDerivAt b (-(deriv (deriv (g t₀)) y / (2 * deriv (g t₀) y)) - a) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ z ∈ closedBall y ε, g t z = 0 ↔ z = b t := by
  obtain ⟨m, ε, b, hm, hε, hεR, hb0, hbd, hl⟩ :=
    hg.joint.exists_branch hI hUo hR hU ht₀ hs hreg hy hy0
  have hεU : closedBall y ε ⊆ U := hεR.trans (ball_subset_closedBall.trans hU)
  have hyU : y ∈ U := hU hy
  have hder : ∀ᶠ t in 𝓝 t₀, (∀ i < m, iteratedDeriv i (g t) (b t) = 0) ∧
      iteratedDeriv m (g t) (b t) ≠ 0 := hl.mono fun t ⟨h, ht⟩ ↦
    ht.iteratedDeriv_const hUo hεU (ht.mem ⟨0, hm⟩)
  have hbv := hbd.hasDerivAt
  -- a repeated zero contradicts the equation
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hu := hg.iterate hI hUo k
    have h1 := hu.joint.velocity hI hUo ht₀ hbv (by rw [hb0]; exact hyU)
      (hder.mono fun t ht ↦ ht.1 k (by omega))
    obtain ⟨h2, h3⟩ := hder.self_of_nhds
    rw [hb0] at h1 h2 h3
    have e1 : deriv (fun z ↦ iteratedDeriv k (g t₀) z) y = 0 := by
      have := h2 (k + 1) (by omega)
      rwa [iteratedDeriv_succ] at this
    have e2 := hu.eq t₀ ht₀ y hyU
    simp only at e1 e2
    rw [e1, mul_zero, zero_eq_neg] at h1
    rw [h1, e1, h2 k (by omega), mul_zero, mul_zero, add_zero, add_zero] at e2
    refine h3 ?_
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    simpa using e2.symm
  subst hm1
  have hD : deriv (g t₀) y ≠ 0 := by
    have := hder.self_of_nhds.2
    rwa [hb0, iteratedDeriv_one] at this
  have hzero : ∀ᶠ t in 𝓝 t₀, g t (b t) = 0 := hder.mono fun t ht ↦ by
    simpa using ht.1 0 one_pos
  refine ⟨hD, ε, b, hε, hb0, ?_, ?_⟩
  · have h1 := hg.joint.velocity hI hUo ht₀ hbv (by rw [hb0]; exact hyU) hzero
    rw [hb0, hg.eq t₀ ht₀ y hyU, hy0, mul_zero, add_zero] at h1
    convert hbv using 1
    field_simp
    linear_combination -2 * h1
  · filter_upwards [hl] with t ⟨h, ht⟩ z hz
    rw [ht.zero_iff hεU hz]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

/-- The ratio in the velocity is a sum over the other zeros and a regular part. -/
theorem ratio_eq_sum {G h : ℂ → ℂ} {n : ℕ} {p : Fin n → ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) (heq : ∀ z ∈ U, G z = (∏ j, (z - p j)) * h z) (i : Fin n)
    (hi : p i ∈ U) (hne : h (p i) ≠ 0) (hinj : ∀ j, j ≠ i → p j ≠ p i) :
    deriv (deriv G) (p i) / (2 * deriv G (p i)) =
      (∑ j, (p i - p j)⁻¹) + logDeriv h (p i) := by
  let k : ℂ → ℂ := fun z ↦ (∏ j ∈ Finset.univ.erase i, (z - p j)) * h z
  have hk : DifferentiableOn ℂ k U :=
    (DifferentiableOn.fun_finset_prod fun j _ ↦ by fun_prop).mul hh
  have hGk : ∀ z ∈ U, G z = (z - p i) * k z := fun z hz ↦ by
    rw [heq z hz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]
  have hd1 : ∀ z ∈ U, deriv G z = k z + (z - p i) * deriv k z := by
    intro z hz
    have h1 : G =ᶠ[𝓝 z] fun z ↦ (z - p i) * k z := eventually_of_mem (hU.mem_nhds hz) hGk
    have h2 : HasDerivAt (fun z ↦ (z - p i) * k z) (1 * k z + (z - p i) * deriv k z) z :=
      ((hasDerivAt_id z).sub_const (p i)).mul (hk.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    rw [h1.deriv_eq, h2.deriv, one_mul]
  have hpU := hU.mem_nhds hi
  have hd2 : deriv (deriv G) (p i) = 2 * deriv k (p i) := by
    have h1 : deriv G =ᶠ[𝓝 (p i)] fun z ↦ k z + (z - p i) * deriv k z :=
      eventually_of_mem hpU hd1
    have h2 : HasDerivAt (fun z ↦ k z + (z - p i) * deriv k z)
        (deriv k (p i) + (1 * deriv k (p i) + (p i - p i) * deriv (deriv k) (p i))) (p i) :=
      (hk.differentiableAt hpU).hasDerivAt.add (((hasDerivAt_id (p i)).sub_const (p i)).mul
        ((hk.deriv hU).differentiableAt hpU).hasDerivAt)
    rw [h1.deriv_eq, h2.deriv]
    ring
  have hprod : ∀ j ∈ Finset.univ.erase i, p i - p j ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr (hinj j (Finset.ne_of_mem_erase hj)).symm
  have hlog : logDeriv k (p i) = (∑ j ∈ Finset.univ.erase i, (p i - p j)⁻¹)
      + logDeriv h (p i) := by
    simp only [k]
    rw [logDeriv_mul (p i) (Finset.prod_ne_zero_iff.mpr hprod) hne (by fun_prop)
      (hh.differentiableAt hpU), logDeriv_prod hprod fun j _ ↦ by fun_prop]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  rw [hd2, hd1 _ hi, sub_self, zero_mul, add_zero, mul_div_mul_left _ _ two_ne_zero,
    ← logDeriv_apply k (p i), hlog, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, inv_zero,
    zero_add]

end MMSE.Bounded
