import Contour.Separate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Relations between branches near time zero give continuous zeros at all large real times with
the same relations. The time is `T = -t ^ 2`, so `t = i √T`. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {μ : Measure ℝ}

lemma moment_cheat (μ : Measure ℝ) (s z : ℂ) : moment μ 0 s z = cheat μ (-s) z := by
  unfold moment cheat expInt tilt
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [pow_zero, mul_one, one_mul]
  congr 1
  push_cast
  ring

lemma exists_width (hμ : IsCompact μ.support) : ∃ K : ℝ, 0 < K ∧ ∀ᵐ x ∂μ, |x| ≤ K := by
  obtain ⟨C,hC⟩ := hμ.exists_bound_of_continuousOn (f := fun x : ℝ => x) continuousOn_id
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx
  exact (hC x hx).trans (le_max_left _ _)

/-- The square root of `-T`. -/
def turn (T : ℂ) : ℂ := Complex.I * T^(1/2 : ℂ)

lemma turn_sq {T : ℂ} : turn T ^ 2 = -T := by
  unfold turn
  rw [mul_pow, Complex.I_sq, ← Complex.cpow_nat_mul,
    show ((2:ℕ):ℂ) * (1/2) = 1 by norm_num, Complex.cpow_one]
  ring

lemma turn_ne {T : ℂ} (hT : T ≠ 0) : turn T ≠ 0 := fun h => by
  have := turn_sq (T:=T)
  rw [h] at this
  exact hT (by simpa using this.symm)

lemma turn_differentiable {T : ℂ} (hT : 0 < T.re) : DifferentiableAt ℂ turn T := by
  unfold turn
  exact (differentiableAt_id.cpow_const (Or.inl hT)).const_mul _

lemma turn_ofReal {T : ℝ} (hT : 0 ≤ T) : turn T = Complex.I * (√T : ℝ) := by
  unfold turn
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hT]
  norm_num

lemma turn_tendsto : Tendsto (fun T : ℝ => turn T) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous fun T : ℝ => Complex.I * (√T : ℝ) := by fun_prop
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [Real.sqrt_zero, Complex.ofReal_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (turn_ofReal (le_of_lt hT)).symm
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact turn_ne (Complex.ofReal_ne_zero.mpr (ne_of_gt hT))

variable {ι κ : Type*} [Fintype ι] [Finite κ] {ρ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ρ i)]
  {z : ι → ℂ → ℂ} {R : κ → ℂ → (ι → ℂ) → ℂ}

/-- Germs of zeros at time zero, continued to all large times with their relations. -/
theorem continue_germs (hρ : ∀ i, IsCompact (ρ i).support) (hz : ∀ i, AnalyticAt ℂ (z i) 0)
    (hz0 : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ), moment (ρ i) 0 (t^2) (z i t) = 0)
    (hR : ∀ k t, t ≠ 0 → ∀ v, DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) => R k q.1 q.2) (t,v))
    (hR0 : ∀ k, ∀ᶠ t in 𝓝[≠] (0:ℂ), R k t (fun i => z i t) = 0) :
    ∃ (t₀ : ℝ) (Z : ι → ℝ → ℂ), 0 < t₀ ∧ (∀ i, ContinuousOn (Z i) (Ici t₀)) ∧
      (∀ i, ∀ T ∈ Ici t₀, heat (ρ i) T (Z i T) = 0) ∧
      (∀ k, ∀ T ∈ Ioi t₀, R k (turn T) (fun i => Z i T) = 0) ∧
      ∀ i j, ρ i = ρ j → (∀ᶠ t in 𝓝[≠] (0:ℂ), z i t ≠ z j t) → ∀ T ∈ Ici t₀,
        deriv (heat (ρ i) T) (Z i T) ≠ 0 → Z i T ≠ Z j T := by
  classical
  have hcont (i : ι) : ∀ᶠ t in 𝓝[≠] (0:ℂ), ContinuousAt (z i) t :=
    ((hz i).eventually_analyticAt.mono fun t ht => ht.continuousAt).filter_mono nhdsWithin_le_nhds
  have hdist : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, (∀ᶠ t in 𝓝[≠] (0:ℂ), z i t ≠ z j t) → z i t ≠ z j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : ∀ᶠ t in 𝓝[≠] (0:ℂ), z i t ≠ z j t
    · exact h.mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h1 => absurd h1 h
  have hall := (eventually_all.mpr hcont).and ((eventually_all.mpr hz0).and
    (eventually_all.mpr hR0))
  obtain ⟨t₀,⟨h1,h2⟩,ht₀⟩ := ((turn_tendsto.eventually
    ((eventually_nhdsNE_eventually_nhds_iff.mpr hall).and hdist)).and self_mem_nhdsWithin).exists
  have ht₀' : 0 < t₀ := ht₀
  have hre : ∀ᶠ s in 𝓝 (t₀:ℂ), 0 < s.re := (Complex.continuous_re.tendsto _).eventually
    (lt_mem_nhds (by simpa using ht₀'))
  have htc : Tendsto turn (𝓝 (t₀:ℂ)) (𝓝 (turn t₀)) :=
    (turn_differentiable (by simpa using ht₀')).continuousAt
  have h3 := htc.eventually h1
  obtain ⟨Z,hZ,hZ0,hZR,hZne⟩ := Bounded.transport (g := fun i => cheat (ρ i))
    (Q := fun k s v => R k (turn s) v) (w := fun i s => z i (turn s)) (t₀ := t₀)
    (fun i => by
      obtain ⟨K,hK0,hK⟩ := exists_width (hρ i)
      exact flow_cheat hK hK0) ht₀'
    (fun k s hs v => by
      have hs0 : s ≠ 0 := fun h => by simp [h] at hs
      exact (hR k (turn s) (turn_ne hs0) v).comp (s,v)
        (f := fun q : ℂ × (ι → ℂ) => (turn q.1,q.2))
        (((turn_differentiable hs).comp (s,v) (f := fun q : ℂ × (ι → ℂ) => q.1)
          differentiableAt_fst).prodMk differentiableAt_snd))
    (fun i => by
      filter_upwards [h3,hre] with s hs hs'
      exact (hs.1 i).comp (turn_differentiable hs').continuousAt)
    (fun i => by
      filter_upwards [h3] with s hs
      have := hs.2.1 i
      rwa [moment_cheat, turn_sq, neg_neg] at this)
    (fun k => by
      filter_upwards [h3] with s hs
      exact hs.2.2 k)
  refine ⟨t₀,Z,ht₀',hZ,fun i T hT => ?_,hZR,fun i j hij hev T hT hd => ?_⟩
  · rw [← cheat_ofReal]
    exact hZ0 i T hT
  · refine hZne i j (by rw [hij]) (h2 i j hev) T hT ?_
    have : cheat (ρ i) T = heat (ρ i) T := funext fun w => cheat_ofReal _ _ _
    rwa [this]

end MMSE.Symm
