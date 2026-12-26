import Bounded.Relation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact

/-! Relations between zeros near a positive time hold for continuous zeros at all later times.
Collisions are avoided by a small shift of the time in the imaginary direction, which then tends
to zero. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

theorem Heat.time_shift {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} (h : Heat g a a₀ univ univ) (c : ℂ) :
    Heat (fun t z ↦ g (t + c) z) a a₀ univ univ := by
  refine ⟨⟨?_, fun z _ ↦ ?_, fun t _ ↦ h.joint.space _ (mem_univ _)⟩, fun t _ z _ ↦ ?_⟩
  · exact h.joint.cont.comp (f := fun q : ℂ × ℂ ↦ (q.1 + c, q.2)) (by fun_prop)
      fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩
  · exact (h.joint.time z (mem_univ _)).comp (f := fun t ↦ t + c) (by fun_prop)
      fun _ _ ↦ mem_univ _
  · have := h.eq (t + c) (mem_univ _) z (mem_univ _)
    rw [← this]
    exact deriv_comp_add_const (fun s ↦ g s z) c t

/-- An entire solution, never identically zero, with a linear size bound that survives small
imaginary shifts of the time. -/
structure Flow (g : ℂ → ℂ → ℂ) : Prop where
  heat : Heat g 0 0 univ univ
  ne : ∀ s, ∃ z, g s z ≠ 0
  tame : ∀ T₀ T₁, ∃ L, 1 ≤ L ∧
    ∀ᶠ σ : ℝ in 𝓝 0, Tame (fun t z ↦ g (t + σ * Complex.I) z) T₀ T₁ L

theorem Flow.continuous {g : ℂ → ℂ → ℂ} (h : Flow g) : Continuous fun q : ℂ × ℂ ↦ g q.1 q.2 := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  exact h.heat.joint.cont

/-- Lines without collisions exist at arbitrarily small distance from the time axis. -/
theorem exists_quiet_line {ι : Type*} [Finite ι] {g : ι → ℂ → ℂ → ℂ} (hg : ∀ i, Flow (g i))
    {P : ℝ → Prop} (hP : ∀ᶠ σ in 𝓝 0, P σ) :
    ∃ σ, P σ ∧ ∀ i (t : ℝ), (t : ℂ) + σ * Complex.I ∉ Collision (g i) := by
  have h1 : (⋃ i, Complex.im '' Collision (g i)).Countable :=
    countable_iUnion fun i ↦ ((hg i).heat.countable_collision (hg i).ne).image _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hP
  obtain ⟨σ, hσ, h2⟩ := (h1.dense_compl ℝ).exists_between hε
  refine ⟨σ, hball σ ?_, fun i t h ↦ hσ (mem_iUnion.mpr ⟨i, _, h, by simp⟩)⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

variable {ι κ : Type*} [Fintype ι] [Finite κ] {g : ι → ℂ → ℂ → ℂ} {Q : κ → ℂ → (ι → ℂ) → ℂ}
  {w : ι → ℂ → ℂ} {t₀ : ℝ}

/-- One shifted line with paths over a long interval. -/
theorem exists_shifted (hg : ∀ i, Flow (g i)) (ht₀ : 0 < t₀)
    (hQ : ∀ k s, 0 < s.re → ∀ v, DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ Q k q.1 q.2) (s, v))
    (hw : ∀ i, ∀ᶠ s in 𝓝 (t₀ : ℂ), ContinuousAt (w i) s)
    (hw0 : ∀ i, ∀ᶠ s in 𝓝 (t₀ : ℂ), g i s (w i s) = 0)
    (hQ0 : ∀ k, ∀ᶠ s in 𝓝 (t₀ : ℂ), Q k s (fun i ↦ w i s) = 0)
    (n : ℕ) :
    ∃ (σ : ℝ) (Z : ι → ℝ → ℂ), |σ| < 1 / (n + 1) ∧
      (∀ i, ContinuousOn (Z i) (Icc t₀ (t₀ + n + 1))) ∧
      (∀ i, Z i t₀ = w i (t₀ + σ * Complex.I)) ∧
      (∀ i, ∀ t ∈ Icc t₀ (t₀ + n + 1), g i (t + σ * Complex.I) (Z i t) = 0) ∧
      (∀ k, ∀ t ∈ Ioo t₀ (t₀ + n + 1), Q k (t + σ * Complex.I) (fun i ↦ Z i t) = 0) ∧
      ∀ i j, g i = g j → w i t₀ ≠ w j t₀ → ∀ t ∈ Icc t₀ (t₀ + n + 1), Z i t ≠ Z j t := by
  choose L hL hT using fun i ↦ (hg i).tame t₀ (t₀ + n + 1)
  have hline : Tendsto (fun σ : ℝ ↦ (t₀ : ℂ) + σ * Complex.I) (𝓝 0) (𝓝 t₀) := by
    have : Continuous fun σ : ℝ ↦ (t₀ : ℂ) + σ * Complex.I := by fun_prop
    simpa using this.tendsto 0
  have hne' : ∀ᶠ σ : ℝ in 𝓝 0, ∀ i j, w i t₀ ≠ w j t₀ →
      w i (t₀ + σ * Complex.I) ≠ w j (t₀ + σ * Complex.I) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : w i t₀ ≠ w j t₀
    · exact (hline.eventually (((hw i).self_of_nhds.ne_iff_eventually_ne
        (hw j).self_of_nhds).mp h)).mono fun σ hσ _ ↦ hσ
    · exact Eventually.of_forall fun σ h1 ↦ absurd h1 h
  have hsmall : ∀ᶠ σ : ℝ in 𝓝 0, |σ| < 1 / ((n : ℝ) + 1) :=
    (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  obtain ⟨σ, ⟨h1, h2, h3, h4, h5, h6⟩, hno⟩ := exists_quiet_line hg (hsmall.and
    ((eventually_all.mpr hT).and ((eventually_all.mpr fun i ↦ hline.eventually (hw i)).and
    ((eventually_all.mpr fun i ↦ hline.eventually (eventually_eventually_nhds.mpr (hw0 i))).and
    ((eventually_all.mpr fun k ↦ hline.eventually (eventually_eventually_nhds.mpr (hQ0 k))).and
      hne')))))
  have hmove {p : ℂ → Prop} (hp : ∀ᶠ s in 𝓝 ((t₀ : ℂ) + σ * Complex.I), p s) :
      ∀ᶠ s in 𝓝 (t₀ : ℂ), p (s + σ * Complex.I) :=
    ((continuous_add_const (σ * Complex.I)).tendsto (t₀ : ℂ)).eventually hp
  obtain ⟨Z, hZ, hZs, hZ0, hZQ, hZne⟩ := exists_relation
    (G := fun i t z ↦ g i (t + σ * Complex.I) z) (Q := fun k s v ↦ Q k (s + σ * Complex.I) v)
    (w := fun i s ↦ w i (s + σ * Complex.I)) (t₀ := t₀) (T₁ := t₀ + n + 1) hL h2
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith) ht₀
    (fun i t _ ⟨z, hz⟩ ↦ hno i t ⟨z, hz⟩)
    (fun k s hs v ↦ by
      have h7 : 0 < (s + σ * Complex.I).re := by simpa using hs
      exact (hQ k _ h7 v).comp (s, v) (f := fun q : ℂ × (ι → ℂ) ↦ (q.1 + σ * Complex.I, q.2))
        (by fun_prop))
    (fun i ↦ (h3 i).comp (f := fun s : ℂ ↦ s + σ * Complex.I)
      (continuous_add_const _).continuousAt) (fun i ↦ hmove (h4 i)) (fun k ↦ hmove (h5 k))
  refine ⟨σ, Z, h1, hZ, hZs, hZ0, hZQ, fun i j hgij hwij ↦ hZne i j ?_ (h6 i j hwij)⟩
  rw [hgij]

/-- Relations between holomorphic zeros near a positive time, continued along the real axis. -/
theorem transport (hg : ∀ i, Flow (g i)) (ht₀ : 0 < t₀)
    (hQ : ∀ k s, 0 < s.re → ∀ v, DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ Q k q.1 q.2) (s, v))
    (hw : ∀ i, ∀ᶠ s in 𝓝 (t₀ : ℂ), ContinuousAt (w i) s)
    (hw0 : ∀ i, ∀ᶠ s in 𝓝 (t₀ : ℂ), g i s (w i s) = 0)
    (hQ0 : ∀ k, ∀ᶠ s in 𝓝 (t₀ : ℂ), Q k s (fun i ↦ w i s) = 0) :
    ∃ Z : ι → ℝ → ℂ, (∀ i, ContinuousOn (Z i) (Ici t₀)) ∧ (∀ i, ∀ t ∈ Ici t₀, g i t (Z i t) = 0) ∧
      (∀ k, ∀ t ∈ Ioi t₀, Q k t (fun i ↦ Z i t) = 0) ∧
      ∀ i j, g i = g j → w i t₀ ≠ w j t₀ → ∀ t ∈ Ici t₀, deriv (g i t) (Z i t) ≠ 0 → Z i t ≠ Z j t := by
  choose σ Y hσ hY hYs hY0 hYQ hYne using exists_shifted hg ht₀ hQ hw hw0 hQ0
  have hσ0 : Tendsto σ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (hσ n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlong (T : ℝ) : ∀ᶠ n : ℕ in atTop, T < t₀ + n + 1 := by
    filter_upwards [eventually_ge_atTop ⌈T - t₀⌉₊] with n hn
    have h1 := Nat.le_ceil (T - t₀)
    have h2 : ((⌈T - t₀⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hstart (i : ι) : ∀ᶠ n in atTop, ‖Y n i t₀‖ ≤ ‖w i t₀‖ + 1 := by
    have h1 : Tendsto (fun n ↦ w i ((t₀ : ℂ) + σ n * Complex.I)) atTop (𝓝 (w i t₀)) := by
      refine (hw i).self_of_nhds.tendsto.comp ?_
      have : Continuous fun σ : ℝ ↦ (t₀ : ℂ) + σ * Complex.I := by fun_prop
      simpa using (this.tendsto 0).comp hσ0
    filter_upwards [h1.norm.eventually (ge_mem_nhds (lt_add_one _))] with n hn
    rwa [hYs]
  -- bounds and a modulus of continuity that do not depend on the shift
  have hbound (i : ι) (T : ℝ) : ∃ R, ∀ᶠ n in atTop, ∀ t ∈ Icc t₀ T, ‖Y n i t‖ ≤ R := by
    obtain ⟨L, hL, hT⟩ := (hg i).tame t₀ T
    obtain ⟨R, -, hR⟩ := exists_bound hL t₀ T (‖w i t₀‖ + 1)
    refine ⟨R, ?_⟩
    filter_upwards [hσ0.eventually hT, hlong T, hstart i] with n h1 h2 h3
    have hsub : Icc t₀ T ⊆ Icc t₀ (t₀ + n + 1) := Icc_subset_Icc_right h2.le
    exact hR _ T (Y n i) h1 le_rfl ((hY n i).mono hsub) (fun t ht ↦ hY0 n i t (hsub ht)) h3
  have hmod (i : ι) (T : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ, 0 < δ ∧ ∀ t ∈ Icc t₀ T, ∀ t' ∈ Icc t₀ T,
      t ≤ t' → t' - t ≤ δ → ∀ᶠ n in atTop, ‖Y n i t - Y n i t'‖ ≤ η := by
    obtain ⟨L, hL, hT⟩ := (hg i).tame t₀ T
    obtain ⟨R, hR⟩ := hbound i T
    obtain ⟨δ, hδ, h⟩ := exists_modulus (R := R) hL hη
    refine ⟨δ, hδ, fun t ht t' ht' htt hd ↦ ?_⟩
    filter_upwards [hσ0.eventually hT, hlong T, hR] with n h1 h2 h3
    have hsub : Icc t t' ⊆ Icc t₀ T := Icc_subset_Icc ht.1 ht'.2
    have hsub' : Icc t₀ T ⊆ Icc t₀ (t₀ + n + 1) := Icc_subset_Icc_right h2.le
    exact h _ t₀ T t t' (Y n i) h1 ht.1 ht'.2 htt hd ((hY n i).mono (hsub.trans hsub'))
      (fun s hs ↦ hY0 n i s (hsub' (hsub hs))) fun s hs ↦ h3 s (hsub hs)
  -- the limit
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hlim (i : ι) (t : ℝ) : ∃ z, t ∈ Ici t₀ → Tendsto (fun n ↦ Y n i t) U (𝓝 z) := by
    by_cases ht : t ∈ Ici t₀
    · obtain ⟨R, hR⟩ := hbound i t
      have h1 : ((U.map fun n ↦ Y n i t : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (closedBall 0 R) := by
        rw [le_principal_iff, Ultrafilter.coe_map]
        have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ s ∈ Icc t₀ t, ‖Y n i s‖ ≤ R := hU hR
        change ∀ᶠ n in (U : Filter ℕ), Y n i t ∈ closedBall (0 : ℂ) R
        filter_upwards [h2] with n hn
        simpa using hn t (right_mem_Icc.mpr ht)
      obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds _ h1
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose Z hZ using hlim
  have hσU : Tendsto σ U (𝓝 0) := hσ0.mono_left hU
  have htime (t : ℝ) : Tendsto (fun n ↦ (t : ℂ) + σ n * Complex.I) U (𝓝 t) := by
    have : Continuous fun σ : ℝ ↦ (t : ℂ) + σ * Complex.I := by fun_prop
    simpa using (this.tendsto 0).comp hσU
  have hzero (i : ι) (t : ℝ) (ht : t ∈ Ici t₀) : g i t (Z i t) = 0 := by
    have h1 : Tendsto (fun n ↦ g i (t + σ n * Complex.I) (Y n i t)) U (𝓝 (g i t (Z i t))) :=
      ((hg i).continuous.tendsto ((t : ℂ), Z i t)).comp ((htime t).prodMk_nhds (hZ i t ht))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU (hlong t)] with n hn
    exact (hY0 n i t ⟨ht, hn.le⟩).symm
  refine ⟨Z, fun i T hT ↦ ?_, hzero, fun k t ht ↦ ?_, fun i j hgij hwij t ht hd he ↦ ?_⟩
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ, hδ, h⟩ := hmod i (T + 1) (half_pos hη)
    refine ⟨min δ 1, lt_min hδ one_pos, fun {t} ht hd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hd
    have h1 : T ∈ Icc t₀ (T + 1) := ⟨hT, by linarith⟩
    have h2 : t ∈ Icc t₀ (T + 1) := ⟨ht, by linarith [min_le_right δ 1]⟩
    have h3 : ∀ᶠ n in atTop, ‖Y n i t - Y n i T‖ ≤ η / 2 := by
      rcases le_total t T with h4 | h4
      · exact h t h2 T h1 h4 (by linarith [min_le_left δ 1])
      · refine (h T h1 t h2 h4 (by linarith [min_le_left δ 1])).mono fun n hn ↦ ?_
        rwa [norm_sub_rev]
    have h5 := le_of_tendsto ((hZ i t ht).sub (hZ i T hT)).norm (hU h3)
    rw [dist_eq_norm]
    linarith
  · have ht' : t ∈ Ici t₀ := Ioi_subset_Ici_self ht
    have h1 : Tendsto (fun n ↦ Q k (t + σ n * Complex.I) (fun i ↦ Y n i t)) U
        (𝓝 (Q k t (fun i ↦ Z i t))) := by
      have h2 : ContinuousAt (fun q : ℂ × (ι → ℂ) ↦ Q k q.1 q.2) ((t : ℂ), fun i ↦ Z i t) :=
        (hQ k t (by rw [Complex.ofReal_re]; exact ht₀.trans ht) _).continuousAt
      exact h2.tendsto.comp ((htime t).prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ hZ i t ht'))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU (hlong t)] with n hn
    exact (hYQ n k t ⟨ht, hn⟩).symm
  · obtain ⟨R, ρ, b, hR, hρ, -, -, -, hb⟩ := (hg i).heat.joint.exists_holomorphic isOpen_univ
      isOpen_univ (mem_univ _) (mem_univ _) (hzero i t ht) hd
    have h1 := (hZ i t ht).eventually (ball_mem_nhds _ hR)
    have h2 := (hZ j t ht).eventually (ball_mem_nhds _ hR)
    rw [← he] at h2
    obtain ⟨n, h3, h4, h5, h6⟩ := (h1.and (h2.and (((htime t).eventually
      (ball_mem_nhds _ hρ)).and (hU (hlong t))))).exists
    have htm : t ∈ Icc t₀ (t₀ + n + 1) := ⟨ht, h6.le⟩
    refine hYne n i j hgij hwij t htm ?_
    rw [((hb _ h5).2 _ (ball_subset_closedBall h3)).mp (hY0 n i t htm),
      ((hb _ h5).2 _ (ball_subset_closedBall h4)).mp (by rw [hgij]; exact hY0 n j t htm)]

end MMSE.Bounded
