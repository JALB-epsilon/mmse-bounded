import Bounded.Residue

/-! Velocities of zeros of a solution and of the Wronskian from the principal parts. The
common zeros are included, with all multiplicities. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {y : ℂ}

/-- The space derivatives in factored form. -/
theorem factored_derivs {F δ : ℂ → ℂ} {m : ℕ} (hδ : AnalyticAt ℂ δ y)
    (hF : ∀ᶠ z in 𝓝 y, F z = (z - y) ^ m * δ z) :
    (∀ᶠ z in 𝓝 y, (z - y) * deriv F z = (z - y) ^ m * (m * δ z + (z - y) * deriv δ z)) ∧
    ∀ᶠ z in 𝓝 y, (z - y) ^ 2 * deriv (deriv F) z = (z - y) ^ m *
      (m * (m - 1) * δ z + 2 * m * ((z - y) * deriv δ z) + (z - y) ^ 2 * deriv (deriv δ) z) := by
  have key {G γ : ℂ → ℂ} (hγ : AnalyticAt ℂ γ y) (hG : ∀ᶠ z in 𝓝 y, G z = (z - y) ^ m * γ z) :
      ∀ᶠ z in 𝓝 y, (z - y) * deriv G z = (z - y) ^ m * (m * γ z + (z - y) * deriv γ z) := by
    filter_upwards [hG.eventually_nhds, hγ.eventually_analyticAt] with z hz hγz
    have h2 : HasDerivAt (fun z ↦ (z - y) ^ m * γ z)
        ((m : ℂ) * (z - y) ^ (m - 1) * 1 * γ z + (z - y) ^ m * deriv γ z) z :=
      (((hasDerivAt_id z).sub_const y).pow m).mul hγz.differentiableAt.hasDerivAt
    rw [EventuallyEq.deriv_eq hz, h2.deriv]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have h1 := key hδ hF
  have hd1 : AnalyticAt ℂ (fun z ↦ m * δ z + (z - y) * deriv δ z) y :=
    (analyticAt_const.mul hδ).add ((analyticAt_id.sub analyticAt_const).mul hδ.deriv)
  refine ⟨h1, ?_⟩
  have h2 := key hd1 h1
  -- the function has to be differentiable for the product rule, which holds in factored form
  have hFa : AnalyticAt ℂ F y :=
    (((analyticAt_id.sub analyticAt_const).pow m).mul hδ).congr (hF.mono fun _ h ↦ h.symm)
  filter_upwards [h1, h2, hFa.eventually_analyticAt, hδ.eventually_analyticAt] with z e1 e2 hFz hδz
  have e3 : HasDerivAt (fun z ↦ (z - y) * deriv F z)
      (1 * deriv F z + (z - y) * deriv (deriv F) z) z :=
    ((hasDerivAt_id z).sub_const y).mul hFz.deriv.differentiableAt.hasDerivAt
  have e4 : HasDerivAt (fun z ↦ m * δ z + (z - y) * deriv δ z)
      (m * deriv δ z + (1 * deriv δ z + (z - y) * deriv (deriv δ) z)) z :=
    (hδz.differentiableAt.hasDerivAt.const_mul _).add
      (((hasDerivAt_id z).sub_const y).mul hδz.deriv.differentiableAt.hasDerivAt)
  rw [e3.deriv, e4.deriv] at e2
  linear_combination e2 - e1

/-- A function that vanishes on a punctured neighborhood has zero value and derivative. -/
theorem value_deriv_zero {Θ : ℂ → ℂ} {Θ' : ℂ} (hd : HasDerivAt Θ Θ' y)
    (h : ∀ᶠ z in 𝓝[≠] y, Θ z = 0) : Θ y = 0 ∧ Θ' = 0 := by
  have h0 : Θ y = 0 := tendsto_nhds_unique
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ h ↦ h.symm))
  have h1 : Θ =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
    by_cases hzy : z = y
    · rw [hzy, h0]
    · exact hz hzy
  exact ⟨h0, hd.unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq h1)⟩

variable {A A' D D' a δ e : ℂ → ℂ} {κ : ℂ} {m n : ℕ}

private theorem first_deriv (hδ : AnalyticAt ℂ δ y) :
    HasDerivAt (fun z ↦ (m : ℂ) * δ z + (z - y) * deriv δ z) ((m + 1) * deriv δ y) y := by
  have := (hδ.differentiableAt.hasDerivAt.const_mul (m : ℂ)).add
    (((hasDerivAt_id y).sub_const y).mul hδ.deriv.differentiableAt.hasDerivAt)
  convert this using 1
  simp only [id, sub_self]
  ring

private theorem second_deriv (hδ : AnalyticAt ℂ δ y) :
    HasDerivAt (fun z ↦ (m : ℂ) * (m - 1) * δ z + 2 * m * ((z - y) * deriv δ z) +
      (z - y) ^ 2 * deriv (deriv δ) z) (m * (m + 1) * deriv δ y) y := by
  have h1 := (hasDerivAt_id y).sub_const y
  have := ((hδ.differentiableAt.hasDerivAt.const_mul ((m : ℂ) * (m - 1))).add
    ((h1.mul hδ.deriv.differentiableAt.hasDerivAt).const_mul (2 * (m : ℂ)))).add
      ((h1.pow 2).mul hδ.deriv.deriv.differentiableAt.hasDerivAt)
  convert this using 1
  simp only [id, sub_self, Pi.pow_apply]
  push_cast
  ring

/-- Residue of the evolution equation of the Wronskian. -/
theorem residue_wronskian (ha : AnalyticAt ℂ a y) (hδ : AnalyticAt ℂ δ y) (he : AnalyticAt ℂ e y)
    (ha0 : a y ≠ 0) (hδ0 : δ y ≠ 0)
    (hA : ∀ᶠ z in 𝓝 y, A z = (z - y) ^ n * a z) (hD : ∀ᶠ z in 𝓝 y, D z = (z - y) ^ m * δ z)
    (hD' : ∀ᶠ z in 𝓝 y, (z - y) * D' z = (z - y) ^ m * e z)
    (heq : ∀ᶠ z in 𝓝 y, A z * D' z = A z * deriv (deriv D) z / 2 - deriv A z * deriv D z +
      deriv (deriv A) z * D z - κ * A z * D z) :
    e y * a y = (m - n) * (a y * deriv δ y) + (2 * n - m) * (deriv a y * δ y) := by
  obtain ⟨hA1, hA2⟩ := factored_derivs ha hA
  obtain ⟨hD1, hD2⟩ := factored_derivs hδ hD
  let a₁ : ℂ → ℂ := fun z ↦ n * a z + (z - y) * deriv a z
  let δ₁ : ℂ → ℂ := fun z ↦ m * δ z + (z - y) * deriv δ z
  let a₂ : ℂ → ℂ := fun z ↦ n * (n - 1) * a z + 2 * n * ((z - y) * deriv a z) +
    (z - y) ^ 2 * deriv (deriv a) z
  let δ₂ : ℂ → ℂ := fun z ↦ m * (m - 1) * δ z + 2 * m * ((z - y) * deriv δ z) +
    (z - y) ^ 2 * deriv (deriv δ) z
  let Θ : ℂ → ℂ := fun z ↦ a z * δ₂ z / 2 - a₁ z * δ₁ z + a₂ z * δ z -
    (z - y) ^ 2 * (κ * a z * δ z) - (z - y) * (a z * e z)
  have hΘ : ∀ᶠ z in 𝓝[≠] y, Θ z = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hA, nhdsWithin_le_nhds hD,
      nhdsWithin_le_nhds hD', nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hA1,
      nhdsWithin_le_nhds hA2, nhdsWithin_le_nhds hD1, nhdsWithin_le_nhds hD2]
      with z hz h1 h2 h3 h4 h5 h6 h7 h8
    have hw : (z - y) ^ (n + m) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    refine (mul_eq_zero.mp ?_).resolve_left hw
    rw [pow_add]
    simp only [Θ, a₁, δ₁, a₂, δ₂]
    linear_combination -(z - y) ^ 2 * h4 + (z - y) * D' z * (z - y) * h1 +
      (z - y) ^ n * a z * (z - y) * h3
      - (z - y) ^ 2 * deriv (deriv D) z / 2 * h1 - (z - y) ^ n * a z / 2 * h8
      + (z - y) * deriv D z * h5
      + (z - y) ^ n * (n * a z + (z - y) * deriv a z) * h7
      - D z * h6 - (z - y) ^ n * (n * (n - 1) * a z + 2 * n * ((z - y) * deriv a z) +
          (z - y) ^ 2 * deriv (deriv a) z) * h2
      + (z - y) ^ 2 * κ * D z * h1 + (z - y) ^ 2 * κ * ((z - y) ^ n * a z) * h2
  have hw := (hasDerivAt_id y).sub_const y
  have hda := ha.differentiableAt.hasDerivAt
  have hdδ := hδ.differentiableAt.hasDerivAt
  have hdΘ := ((((hda.mul (second_deriv (m := m) hδ)).div_const 2).sub
    ((first_deriv (m := n) ha).mul (first_deriv (m := m) hδ))).add
      ((second_deriv (m := n) ha).mul hdδ)).sub
        ((hw.pow 2).mul ((hda.const_mul κ).mul hdδ)) |>.sub
          (hw.mul (hda.mul he.differentiableAt.hasDerivAt))
  obtain ⟨h0, h1⟩ := value_deriv_zero (Θ := Θ) hdΘ hΘ
  simp only [Θ, a₁, δ₁, a₂, δ₂, sub_self] at h0
  simp only [id, sub_self, Pi.pow_apply, Pi.mul_apply] at h1
  have h2 : (m * (m - 1) / 2 - n * m + n * (n - 1) : ℂ) = 0 := by
    have h3 : (m * (m - 1) / 2 - n * m + n * (n - 1) : ℂ) * (a y * δ y) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero ha0 hδ0)
  push_cast at h1
  linear_combination -h1 + (a y * deriv δ y + deriv a y * δ y) * h2

/-- Residue of the heat equation with a zero order term. -/
theorem residue_heat (ha : AnalyticAt ℂ a y) (he : AnalyticAt ℂ e y) (ha0 : a y ≠ 0)
    (hA : ∀ᶠ z in 𝓝 y, A z = (z - y) ^ n * a z)
    (hA' : ∀ᶠ z in 𝓝 y, (z - y) * A' z = (z - y) ^ n * e z)
    (heq : ∀ᶠ z in 𝓝 y, A' z = deriv (deriv A) z / 2 + κ * A z) :
    e y = n * deriv a y := by
  obtain ⟨-, hA2⟩ := factored_derivs ha hA
  let a₂ : ℂ → ℂ := fun z ↦ n * (n - 1) * a z + 2 * n * ((z - y) * deriv a z) +
    (z - y) ^ 2 * deriv (deriv a) z
  let Θ : ℂ → ℂ := fun z ↦ a₂ z / 2 + (z - y) ^ 2 * (κ * a z) - (z - y) * e z
  have hΘ : ∀ᶠ z in 𝓝[≠] y, Θ z = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hA, nhdsWithin_le_nhds hA',
      nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hA2] with z hz h1 h3 h4 h6
    have hw : (z - y) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    refine (mul_eq_zero.mp ?_).resolve_left hw
    simp only [Θ, a₂]
    linear_combination -(z - y) ^ 2 * h4 + (z - y) * h3 - 1 / 2 * h6 - (z - y) ^ 2 * κ * h1
  have hw := (hasDerivAt_id y).sub_const y
  have hda := ha.differentiableAt.hasDerivAt
  have hdΘ := (((second_deriv (m := n) ha).div_const 2).add
    ((hw.pow 2).mul (hda.const_mul κ))).sub (hw.mul he.differentiableAt.hasDerivAt)
  obtain ⟨h0, h1⟩ := value_deriv_zero (Θ := Θ) hdΘ hΘ
  simp only [Θ, a₂, sub_self] at h0
  simp only [id, sub_self, Pi.pow_apply] at h1
  have h2 : (n * (n - 1) / 2 : ℂ) = 0 := by
    have h3 : (n * (n - 1) / 2 : ℂ) * a y = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h3).resolve_right ha0
  push_cast at h1
  linear_combination -h1 + deriv a y * h2

end MMSE.Bounded
