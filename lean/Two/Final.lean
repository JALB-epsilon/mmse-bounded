import Two.Main
import Mathlib.Probability.ConditionalExpectation

/-! **The theorem in the language of Mathlib.** The statements of this file use no definition of the
project. `X` and `Y` are bounded random variables, `Z` and `W` are standard Gaussian and independent of
them, and the error is `E (X - E[X | √s X + Z])²`, with the conditional expectation of Mathlib. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MMSE

section Laws
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- A shift and a reflection do not change the error. -/
theorem same_mmse (hμ : IsCompact μ.support) {t : ℝ}
    (h : ν = μ.map (fun x ↦ x - t) ∨ ν = μ.map (fun x ↦ t - x)) (s : ℝ) : mmse μ s = mmse ν s := by
  rcases h with h | h
  · rw [show ν = Symm.centered μ t from h, Symm.centered_mmse hμ]
  · have hm : μ.map (fun x ↦ t - x) = Symm.mirror (Symm.centered μ t) := by
      rw [Symm.mirror, Symm.centered, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      simp
    rw [h, hm, mirror_mmse, Symm.centered_mmse hμ]

/-- Agreement to infinite order along a sequence tending to zero is enough. -/
theorem laws_of_sequence (hμ : IsCompact μ.support) (hν : IsCompact ν.support) {u : ℕ → ℝ}
    (hu : ∀ k, 0 < u k) (h0 : Tendsto u atTop (𝓝 0))
    (h : ∀ n : ℕ, Tendsto (fun k ↦ (mmse μ (u k) - mmse ν (u k)) / u k ^ n) atTop (𝓝 0)) :
    ∃ t : ℝ, ν = μ.map (fun x ↦ x - t) ∨ ν = μ.map (fun x ↦ t - x) := by
  have hl : map u atTop ≤ 𝓝[>] 0 :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall hu⟩
  obtain ⟨t, h1 | h1⟩ := Two.identification (l := map u atTop) hl hμ hν fun n ↦ tendsto_map' (h n)
  · exact ⟨t, Or.inl h1.symm⟩
  · refine ⟨t, Or.inr ?_⟩
    have hm : μ.map (fun x ↦ t - x) = Symm.mirror (Symm.centered μ t) := by
      rw [Symm.mirror, Symm.centered, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      simp
    rw [hm, h1, Symm.mirror_twice]

/-- Agreement on a bounded infinite set of positive numbers implies agreement everywhere. -/
theorem mmse_of_infinite (hμ : IsCompact μ.support) (hν : IsCompact ν.support) {S : Set ℝ}
    (hS : S.Infinite) (hb : BddAbove S) (hp : S ⊆ Ioi 0) (h : ∀ s ∈ S, mmse μ s = mmse ν s) :
    ∀ s : ℝ, 0 < s → mmse μ s = mmse ν s := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨a, ha, hacc⟩ := hS.exists_accPt_of_subset_isCompact (isCompact_Icc (a := 0) (b := b))
    fun x hx ↦ ⟨(hp hx).le, hb hx⟩
  rcases ha.1.eq_or_lt with rfl | h0
  · have : (𝓝[≠] (0 : ℝ) ⊓ 𝓟 S).NeBot := hacc
    have hl : 𝓝[≠] (0 : ℝ) ⊓ 𝓟 S ≤ 𝓝[>] 0 :=
      inf_le_inf nhdsWithin_le_nhds (principal_mono.mpr hp)
    refine (Symm.repr hμ).flat_global (Symm.repr hν) hl fun n ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self S)] with s hs
    rw [h s hs, sub_self, zero_div]
  · have hf : AnalyticOnNhd ℝ (mmse μ) (Ioi 0) := fun x hx ↦ (Symm.repr hμ).analytic hx
    have hg : AnalyticOnNhd ℝ (mmse ν) (Ioi 0) := fun x hx ↦ (Symm.repr hν).analytic hx
    refine hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioi h0 ?_
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hacc).mono fun x hx ↦ ⟨h x hx.2, hx.1⟩

end Laws

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X Z : Ω → ℝ} {Y W : Ω' → ℝ}

/-- A bounded input has a law with compact support and gives a channel. -/
theorem bounded_channel (hX : Measurable X) (hZ : Measurable Z) (hz : P.map Z = gaussianReal 0 1)
    (hi : IndepFun X Z P) (hb : ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C) :
    IsCompact (P.map X).support ∧ Channel P X Z (P.map X) := by
  obtain ⟨C, hC⟩ := hb
  have := Measure.isProbabilityMeasure_map (μ := P) hX.aemeasurable
  have h1 : IsCompact (P.map X).support := Symm.compact_of_bound (K := C)
    ((ae_map_iff hX.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).mpr hC)
  exact ⟨h1, ⟨hX.aemeasurable, rfl⟩, ⟨hZ.aemeasurable, hz⟩, hi, hX, hZ,
    SamplingLaw.CompactLaw.compact_int h1 (by fun_prop)⟩

/-- **Main theorem.** For two bounded inputs of a Gaussian channel the following are equivalent: one
law is the other up to a shift and a reflection; the errors agree at every `s ≥ 0`; they agree on an
infinite bounded set of positive `s`; they agree to infinite order along a sequence tending to zero. -/
theorem bounded_inputs (hX : Measurable X) (hZ : Measurable Z) (hz : P.map Z = gaussianReal 0 1)
    (hi : IndepFun X Z P) (hb : ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C)
    (hY : Measurable Y) (hW : Measurable W) (hw : P'.map W = gaussianReal 0 1)
    (hi' : IndepFun Y W P') (hb' : ∃ C : ℝ, ∀ᵐ ω ∂P', |Y ω| ≤ C) :
    let f := fun s : ℝ ↦
      ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P
    let g := fun s : ℝ ↦
      ∫ ω, (Y ω - P'[Y | MeasurableSpace.comap (fun ω ↦ √s * Y ω + W ω) inferInstance] ω) ^ 2 ∂P'
    List.TFAE [
      ∃ t : ℝ, P'.map Y = P.map (fun ω ↦ X ω - t) ∨ P'.map Y = P.map (fun ω ↦ t - X ω),
      ∀ s : ℝ, 0 ≤ s → f s = g s,
      ∃ S : Set ℝ, S.Infinite ∧ BddAbove S ∧ S ⊆ Ioi 0 ∧ ∀ s ∈ S, f s = g s,
      ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ n : ℕ, Tendsto (fun k ↦ (f (u k) - g (u k)) / u k ^ n) atTop (𝓝 0)] := by
  intro f g
  have := Measure.isProbabilityMeasure_map (μ := P) hX.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P') hY.aemeasurable
  obtain ⟨c1, C1⟩ := bounded_channel hX hZ hz hi hb
  obtain ⟨c2, C2⟩ := bounded_channel hY hW hw hi' hb'
  have hf : f = mmse (P.map X) := funext fun s ↦ (C1.formula s).2
  have hg : g = mmse (P'.map Y) := funext fun s ↦ (C2.formula s).2
  have e1 (t : ℝ) : P.map (fun ω ↦ X ω - t) = (P.map X).map (fun x ↦ x - t) :=
    (Measure.map_map (g := fun x : ℝ ↦ x - t) (by fun_prop) hX).symm
  have e2 (t : ℝ) : P.map (fun ω ↦ t - X ω) = (P.map X).map (fun x ↦ t - x) :=
    (Measure.map_map (g := fun x : ℝ ↦ t - x) (by fun_prop) hX).symm
  simp only [e1, e2, hf, hg]
  tfae_have 1 → 2 := fun ⟨t, h⟩ s _ ↦ same_mmse c1 h s
  tfae_have 2 → 3 := fun h ↦ ⟨Ioc 0 1, Ioc_infinite one_pos, bddAbove_Ioc, fun s hs ↦ hs.1,
    fun s hs ↦ h s hs.1.le⟩
  tfae_have 3 → 4 := by
    rintro ⟨S, h1, h2, h3, h4⟩
    have h5 := mmse_of_infinite c1 c2 h1 h2 h3 h4
    refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun n ↦ tendsto_const_nhds.congr fun k ↦ ?_⟩
    rw [h5 _ (by positivity), sub_self, zero_div]
  tfae_have 4 → 1 := fun ⟨u, h1, h2, h3⟩ ↦ laws_of_sequence c1 c2 h1 h2 h3
  tfae_finish

/-- **Separation.** If the laws are not equal up to a shift and a reflection, then the errors differ by
at least a power of `s` at every small `s > 0`. -/
theorem bounded_separate (hX : Measurable X) (hZ : Measurable Z) (hz : P.map Z = gaussianReal 0 1)
    (hi : IndepFun X Z P) (hb : ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C)
    (hY : Measurable Y) (hW : Measurable W) (hw : P'.map W = gaussianReal 0 1)
    (hi' : IndepFun Y W P') (hb' : ∃ C : ℝ, ∀ᵐ ω ∂P', |Y ω| ≤ C)
    (hne : ¬ ∃ t : ℝ, P'.map Y = P.map (fun ω ↦ X ω - t) ∨ P'.map Y = P.map (fun ω ↦ t - X ω)) :
    let f := fun s : ℝ ↦
      ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P
    let g := fun s : ℝ ↦
      ∫ ω, (Y ω - P'[Y | MeasurableSpace.comap (fun ω ↦ √s * Y ω + W ω) inferInstance] ω) ^ 2 ∂P'
    ∃ n : ℕ, ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → s ^ n ≤ |f s - g s| := by
  intro f g
  by_contra! hcon
  refine hne (((bounded_inputs hX hZ hz hi hb hY hW hw hi' hb').out 3 0).mp ?_)
  choose u hu using fun n : ℕ ↦ hcon n (1 / ((n : ℝ) + 1)) (by positivity)
  have h0 : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hu n).1.le) (fun n ↦ (hu n).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, fun k ↦ (hu k).1, h0, fun n ↦ ?_⟩
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (n + 1)] with k hk
  obtain ⟨h1, h2, h3⟩ := hu k
  have h4 : u k ≤ 1 := h2.le.trans (by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)])
  have hn : 0 < u k ^ n := pow_pos h1 n
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hn.le, div_le_iff₀ hn]
  calc |f (u k) - g (u k)| ≤ u k ^ k := h3.le
    _ ≤ u k ^ (n + 1) := pow_le_pow_of_le_one h1.le h4 hk
    _ = u k * u k ^ n := by ring

/-! ### The hypotheses can be satisfied, and the error is the expected one at `s = 0` -/

/-- Every law with compact support is the law of a bounded input of some Gaussian channel. -/
theorem exists_input (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    ∃ (P : Measure (ℝ × ℝ)) (X Z : ℝ × ℝ → ℝ), IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Z ∧
      P.map X = μ ∧ P.map Z = gaussianReal 0 1 ∧ IndepFun X Z P ∧ ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C := by
  have h1 : (μ.prod (gaussianReal 0 1)).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  have h2 : (μ.prod (gaussianReal 0 1)).map Prod.snd = gaussianReal 0 1 := by
    simp [Measure.map_snd_prod]
  refine ⟨μ.prod (gaussianReal 0 1), Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd,
    h1, h2, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), h1, h2]
    exact Measure.map_id
  · obtain ⟨C, hC⟩ := hμ.isBounded.exists_norm_le
    refine ⟨C, ?_⟩
    have h3 : ∀ᵐ x ∂μ, |x| ≤ C := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx using hC x hx
    rw [← h1] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3

omit [IsProbabilityMeasure P'] in
/-- Without signal the error is the variance. -/
theorem error_zero (hX : Measurable X) (hZ : Measurable Z) (hi : IndepFun X Z P) :
    ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ √0 * X ω + Z ω) inferInstance] ω) ^ 2 ∂P =
      ∫ ω, (X ω - ∫ η, X η ∂P) ^ 2 ∂P := by
  have h0 : (fun ω ↦ √0 * X ω + Z ω) = Z := by funext ω; simp
  rw [h0]
  have h1 : P[X | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ ↦ ∫ η, X η ∂P :=
    condExp_indep_eq hX.comap_le hZ.comap_le
      (comap_measurable X).stronglyMeasurable hi
  refine integral_congr_ae ?_
  filter_upwards [h1] with ω hω
  rw [hω]

end MMSE

#print axioms MMSE.bounded_inputs
#print axioms MMSE.bounded_separate
#print axioms MMSE.exists_input
#print axioms MMSE.error_zero
