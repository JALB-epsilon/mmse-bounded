import Match.Side

/-! The equation at one point and one Hermite root, at late times. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

/-- The law or its reflection. -/
def side (μ : Measure ℝ) : Bool → Measure ℝ
  | true => μ
  | false => mirror μ

/-- The sign of an orientation. -/
def sg : Bool → ℂ
  | true => 1
  | false => -1

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance (σ : Bool) : IsProbabilityMeasure (side μ σ) := by
  cases σ <;> unfold side <;> infer_instance

omit [IsProbabilityMeasure μ] in
lemma side_compact (hμ : IsCompact μ.support) (σ : Bool) : IsCompact (side μ σ).support := by
  cases σ
  · exact mirror_compact hμ
  · exact hμ

omit [IsProbabilityMeasure μ] in
lemma side_moment (σ : Bool) (s z : ℂ) : moment (side μ σ) 0 s z = moment μ 0 s (sg σ*z) := by
  cases σ
  · simp [side, sg, mirror_moment]
  · simp [side, sg]

omit [IsProbabilityMeasure μ] in
lemma side_term (σ : Bool) (s z : ℂ) : term (side μ σ) s z = sg σ * term μ s (sg σ*z) := by
  cases σ
  · simp [side, sg, term, gauss, mirror_moment]
  · simp [side, sg]

/-- The order of a zero of the transform. -/
def ord (μ : Measure ℝ) (w : ℂ) : ℕ := analyticOrderNatAt (M μ) w

/-- The branches at a point in a given orientation. -/
def leaf (hμ : IsCompact μ.support) (w : ℂ) (σ : Bool) :
    Branches (side μ σ) w (ord (side μ σ) w) :=
  (order_at (side_compact hμ σ) w).branches.some

/-- The same branches as zeros of the original law. -/
def germ (hμ : IsCompact μ.support) (w a : ℂ) (σ : Bool) (t : ℂ) : ℂ :=
  sg σ * (leaf hμ w σ).point t a

/-- The orientations with a zero at a point and a Hermite root. -/
def Present (μ : Measure ℝ) (w a : ℂ) (σ : Bool) : Prop := a ∈ zeros (ord (side μ σ) w)

instance (w a : ℂ) (σ : Bool) : Decidable (Present μ w a σ) := Classical.propDecidable _

lemma germ_analytic (hμ : IsCompact μ.support) {w a : ℂ} {σ : Bool} (h : Present μ w a σ) :
    AnalyticAt ℂ (germ hμ w a σ) 0 := by
  unfold germ Branches.point
  exact analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul ((leaf hμ w σ).analytic h)))

lemma germ_tendsto (hμ : IsCompact μ.support) {w a : ℂ} {σ : Bool} (h : Present μ w a σ) :
    Tendsto (germ hμ w a σ) (𝓝 0) (𝓝 (sg σ*w)) := by
  have h1 := (germ_analytic hμ h).continuousAt.tendsto
  have h2 : germ hμ w a σ 0 = sg σ*w := by simp [germ, Branches.point]
  rwa [h2] at h1

lemma germ_zero (hμ : IsCompact μ.support) {w a : ℂ} {σ : Bool} (h : Present μ w a σ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), moment μ 0 (t^2) (germ hμ w a σ t) = 0 := by
  have h1 := ((leaf hμ w σ).root a h).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [h1] with t ht
  rw [germ, ← side_moment]
  exact ht

lemma part_sum (hμ : IsCompact μ.support) (w a t : ℂ) :
    (leaf hμ w true).part a t + (leaf hμ w false).part a t =
      ∑ σ : {σ // Present μ w a σ}, sg σ * term μ (t^2) (germ hμ w a σ t) := by
  have h (σ : Bool) : (leaf hμ w σ).part a t =
      if Present μ w a σ then sg σ * term μ (t^2) (germ hμ w a σ t) else 0 := by
    split_ifs with h
    · rw [Branches.part_of_mem _ h, side_term, germ]
    · exact Branches.part_of_notMem _ h
  rw [h, h, ← Fintype.sum_bool (fun σ => if Present μ w a σ then
    sg σ * term μ (t^2) (germ hμ w a σ t) else 0), ← Finset.sum_filter,
    Finset.sum_subtype (p := Present μ w a) _ (fun σ => by simp)
      (fun σ => sg σ * term μ (t^2) (germ hμ w a σ t))]

/-- The two orientations give different germs. -/
lemma germ_apart (hμ : IsCompact μ.support) {w a : ℂ} (hw : w ≠ 0)
    (σ τ : {σ // Present μ w a σ}) (h : σ ≠ τ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), germ hμ w a σ t ≠ germ hμ w a τ t := by
  have h5 : sg σ*w ≠ sg τ*w := by
    have h6 : (σ:Bool) ≠ τ := fun h7 => h (Subtype.ext h7)
    intro h7
    have h8 := mul_right_cancel₀ hw h7
    rcases σ with ⟨σ,_⟩
    rcases τ with ⟨τ,_⟩
    cases σ <;> cases τ <;> first | exact h6 rfl | (norm_num [sg] at h8)
  exact (((germ_tendsto hμ σ.2).prodMk_nhds (germ_tendsto hμ τ.2)).eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h5)).filter_mono nhdsWithin_le_nhds

/-- Zeros of one law at large times that come from one point and one Hermite root. -/
structure Late (μ : Measure ℝ) (w a : ℂ) (t₀ : ℝ) (Z : {σ // Present μ w a σ} → ℝ → ℂ) : Prop where
  cont : ∀ σ, ContinuousOn (Z σ) (Ici t₀)
  zero : ∀ σ, ∀ T, t₀ ≤ T → heat μ T (Z σ T) = 0
  apart : ∀ σ τ, σ ≠ τ → ∀ T, t₀ ≤ T → deriv (heat μ T) (Z σ T) ≠ 0 → Z σ T ≠ Z τ T

/-- The equation at one point. -/
theorem one_point {l : Filter ℝ} [l.NeBot] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (hl : l ≤ 𝓝[>] 0) (ha : Agreement μ ν l) {w : ℂ} (hw : w ≠ 0) (a : ℂ) :
    ∃ (t₀ : ℝ) (Z : {σ // Present μ w a σ} → ℝ → ℂ) (Y : {σ // Present ν w a σ} → ℝ → ℂ),
      Late μ w a t₀ Z ∧ Late ν w a t₀ Y ∧ ∀ T, t₀ < T →
        ∑ σ : {σ // Present μ w a σ}, sg σ * weight μ T (Z σ T) =
          ∑ σ : {σ // Present ν w a σ}, sg σ * weight ν T (Y σ T) := by
  classical
  let ρ : {σ // Present μ w a σ} ⊕ {σ // Present ν w a σ} → Measure ℝ :=
    Sum.elim (fun _ => μ) fun _ => ν
  have hρ (i) : IsProbabilityMeasure (ρ i) := by
    rcases i with i | i <;> (simp only [ρ, Sum.elim_inl, Sum.elim_inr]; infer_instance)
  obtain ⟨t₀,Z,h0,h1,h2,h3,h4⟩ := late (κ := Unit) (ρ := ρ)
    (z := Sum.elim (fun σ => germ hμ w a σ) fun σ => germ hν w a σ)
    (A := fun _ => Sum.elim (fun σ => sg σ) fun σ => -sg σ) (E := fun _ _ => 0)
    (fun i => by rcases i with i | i; exacts [hμ, hν])
    (fun i => by rcases i with i | i; exacts [germ_analytic hμ i.2, germ_analytic hν i.2])
    (fun i => by rcases i with i | i; exacts [germ_zero hμ i.2, germ_zero hν i.2])
    (fun _ => by
      filter_upwards [single_root (leaf hμ w true) (leaf hμ w false) (leaf hν w true)
        (leaf hν w false) hw hl ha a] with t ht
      have h9 := (part_sum hμ w a t).symm.trans (ht.trans (part_sum hν w a t))
      simp only [zero_mul, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, ρ]
      rw [h9, add_neg_cancel])
  refine ⟨t₀, fun σ => Z (Sum.inl σ), fun σ => Z (Sum.inr σ),
    ⟨fun σ => h1 _, fun σ => h2 (Sum.inl σ), fun σ τ h => h4 (Sum.inl σ) (Sum.inl τ) rfl (germ_apart hμ hw σ τ h)⟩,
    ⟨fun σ => h1 _, fun σ => h2 (Sum.inr σ), fun σ τ h => h4 (Sum.inr σ) (Sum.inr τ) rfl (germ_apart hν hw σ τ h)⟩,
    fun T hT => ?_⟩
  have h5 := h3 () T hT
  simp only [zero_mul, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, ρ] at h5
  exact add_neg_eq_zero.mp h5

end MMSE.Symm
