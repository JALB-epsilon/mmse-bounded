import UCounterexample
/-!
# Boundedness cannot be replaced by a finite second moment

`WithoutBound` is the statement of `MMSE.bounded_inputs` with one change: the inputs have a finite second
moment instead of being bounded. `not_withoutBound` proves that it is false. So the theorem for bounded
inputs is not true for formal reasons, and the assumption that the inputs are bounded is used.

This file is not part of the build of this repository. It uses the formal counterexample in
https://github.com/JALB-epsilon/mmse-conjecture-counterexample, tag `manuscript-2026-12-16-r5`, which has the
same versions of Lean and Mathlib. To check it, build that project and run there

    lake env lean WithoutBound.lean
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

def WithoutBound : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (X Z : Ω → ℝ) (Y W : Ω' → ℝ)
    (_ : Measurable X) (_ : Measurable Z) (_ : P.map Z = gaussianReal 0 1)
    (_ : IndepFun X Z P) (_ : Integrable (fun ω ↦ X ω ^ 2) P)
    (_ : Measurable Y) (_ : Measurable W) (_ : P'.map W = gaussianReal 0 1)
    (_ : IndepFun Y W P') (_ : Integrable (fun ω ↦ Y ω ^ 2) P'),
    let f := fun s : ℝ ↦
      ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P
    let g := fun s : ℝ ↦
      ∫ ω, (Y ω - P'[Y | MeasurableSpace.comap (fun ω ↦ √s * Y ω + W ω) inferInstance] ω) ^ 2 ∂P'
    List.TFAE [
      ∃ t : ℝ, P'.map Y = P.map (fun ω ↦ X ω - t) ∨ P'.map Y = P.map (fun ω ↦ t - X ω),
      ∀ s : ℝ, 0 ≤ s → f s = g s,
      ∃ S : Set ℝ, S.Infinite ∧ BddAbove S ∧ S ⊆ Ioi 0 ∧ ∀ s ∈ S, f s = g s,
      ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ n : ℕ, Tendsto (fun k ↦ (f (u k) - g (u k)) / u k ^ n) atTop (𝓝 0)]

theorem not_withoutBound : ¬ WithoutBound := by
  intro h
  obtain ⟨μ, ν, hμ, hν, hi, hj, -, -, -, -, hn, -, H⟩ := MMSE.countable_counterexample
  obtain ⟨a, b, c, d, e, f, g⟩ := H
  have i1 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2) (μ.prod (gaussianReal 0 1)) := hi.comp_fst _
  have i2 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2) (ν.prod (gaussianReal 0 1)) := hj.comp_fst _
  have T := h (ℝ × ℝ) (ℝ × ℝ) (μ.prod (gaussianReal 0 1)) (ν.prod (gaussianReal 0 1))
    Prod.fst Prod.snd Prod.fst Prod.snd measurable_fst measurable_snd c.map_eq e i1
    measurable_fst measurable_snd d.map_eq f i2
  dsimp only at T
  obtain ⟨t, k | k⟩ := (T.out 1 0).mp fun s hs ↦ (g s hs).2.2
  · refine hn (-t) 1 (Or.inl rfl) ?_
    have := Measure.map_map (μ := μ.prod (gaussianReal 0 1)) (g := fun x : ℝ ↦ -t + 1 * x)
      (by fun_prop) (measurable_fst (α := ℝ) (β := ℝ))
    rw [a.map_eq] at this; rw [b.map_eq] at k
    rw [this, k]; congr 1; funext w; simp only [Function.comp]; ring
  · refine hn t (-1) (Or.inr rfl) ?_
    have := Measure.map_map (μ := μ.prod (gaussianReal 0 1)) (g := fun x : ℝ ↦ t + -1 * x)
      (by fun_prop) (measurable_fst (α := ℝ) (β := ℝ))
    rw [a.map_eq] at this; rw [b.map_eq] at k
    rw [this, k]; congr 1; funext w; simp only [Function.comp]; ring

#print axioms not_withoutBound
