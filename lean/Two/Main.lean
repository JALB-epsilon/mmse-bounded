import Two.Whole

/-! **Main theorem.** Two inputs with compact support have the same minimum mean squared error in the
Gaussian channel, at signal strengths tending to zero, if and only if one is the other up to a shift and
a reflection. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem mirror_integral (g : ℝ → ℝ) : ∫ x, g x ∂(Symm.mirror μ) = ∫ x, g (-x) ∂μ :=
  (Homeomorph.neg ℝ).measurableEmbedding.integral_map (μ := μ) g

omit [IsProbabilityMeasure μ] in
/-- The error does not see a reflection. -/
theorem mirror_mmse (s : ℝ) : mmse (Symm.mirror μ) s = mmse μ s := by
  have hK (x y : ℝ) : K s (-x) y = K s x (-y) := by
    rw [K_eq, K_eq]; congr 3; ring
  have ha (y : ℝ) : average (Symm.mirror μ) s y = -average μ s (-y) := by
    rw [average, average, mirror_integral, mirror_integral]
    simp only [hK, mul_neg]
    rw [integral_neg, neg_div]
  have hr (y : ℝ) : risk (Symm.mirror μ) s y = risk μ s (-y) := by
    rw [risk, risk, cost, cost, ha, mirror_integral]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hK]; ring
  rw [mmse, mmse]
  simp only [hr]
  exact integral_neg_eq_self (fun y ↦ risk μ s y) volume

/-- **Compact laws and their error curves.** It is enough that the curves agree at some signal strengths
tending to zero. -/
theorem mmse_determines (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    (∃ᶠ s in 𝓝[>] (0 : ℝ), mmse μ s = mmse ν s) ↔
      ∃ t : ℝ, ν = μ.map (fun x ↦ x - t) ∨ ν = μ.map (fun x ↦ t - x) := by
  have hm (t : ℝ) : Symm.mirror (Symm.centered μ t) = μ.map fun x ↦ t - x := by
    rw [Symm.mirror, Symm.centered, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp
  constructor
  · intro h
    let l : Filter ℝ := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {s | mmse μ s = mmse ν s}
    have hl : l.NeBot := frequently_mem_iff_neBot.mp h
    have ha : Symm.Agreement μ ν l := fun n ↦ by
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ s in l, mmse μ s = mmse ν s := mem_inf_of_right (mem_principal_self _)
      filter_upwards [h1] with s hs
      rw [hs, sub_self, zero_div]
    obtain ⟨t, h1 | h1⟩ := Two.identification (l := l) inf_le_left hμ hν ha
    · exact ⟨t, Or.inl h1.symm⟩
    · refine ⟨t, Or.inr ?_⟩
      rw [← hm, h1, Symm.mirror_twice]
  · rintro ⟨t, h | h⟩
    · refine Eventually.frequently (Eventually.of_forall fun s ↦ ?_)
      have h1 : ν = Symm.centered μ t := h
      rw [h1, Symm.centered_mmse hμ]
    · refine Eventually.frequently (Eventually.of_forall fun s ↦ ?_)
      rw [h, ← hm, mirror_mmse, Symm.centered_mmse hμ]

/-- The same theorem for two Gaussian channels `√s X + Z`, with the error `E (X - E[X | √s X + Z])²`. -/
theorem channel_determines {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X Z : Ω → ℝ} {X' Z' : Ω' → ℝ}
    (C : Channel P X Z μ) (C' : Channel P' X' Z' ν) (hμ : IsCompact μ.support)
    (hν : IsCompact ν.support) :
    (∃ᶠ s in 𝓝[>] (0 : ℝ), curve P X Z s = curve P' X' Z' s) ↔
      ∃ t : ℝ, ν = μ.map (fun x ↦ x - t) ∨ ν = μ.map (fun x ↦ t - x) := by
  rw [← mmse_determines hμ hν]
  simp only [(C.formula _).2, (C'.formula _).2]

end MMSE
