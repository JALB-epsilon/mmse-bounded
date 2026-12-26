import Bounded.OffAxis
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A holomorphic relation between zeros is preserved along an interval without collisions. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {t₀ T₁ L : ℝ}

/-- A continuous zero agrees locally with the holomorphic branch. -/
theorem Heat.follow (hg : Heat g 0 0 univ univ) {S : Set ℝ} {Z : ℝ → ℂ} {T : ℝ}
    (hZ : ContinuousWithinAt Z S T) (hTS : T ∈ S) (hZ0 : ∀ t ∈ S, g t (Z t) = 0)
    (hno : (T : ℂ) ∉ Collision g) :
    ∃ (R ρ : ℝ) (b : ℂ → ℂ), 0 < R ∧ 0 < ρ ∧ DifferentiableOn ℂ b (ball T ρ) ∧ b T = Z T ∧
      (∀ s ∈ ball (T : ℂ) ρ, b s ∈ ball (Z T) R ∧
        ∀ z ∈ closedBall (Z T) R, g s z = 0 ↔ z = b s) ∧ ∀ᶠ t in 𝓝[S] T, Z t = b t := by
  have hz : g T (Z T) = 0 := hZ0 T hTS
  obtain ⟨R, ρ, b, hR, hρ, -, hd, hb0, hb⟩ := hg.joint.exists_holomorphic isOpen_univ isOpen_univ
    (mem_univ _) (mem_univ _) hz fun h ↦ hno ⟨_, hz, h⟩
  refine ⟨R, ρ, b, hR, hρ, hd, hb0, hb, ?_⟩
  filter_upwards [hZ.eventually (ball_mem_nhds _ hR), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds T hρ)] with t h1 h2 h3
  exact ((hb t (ofReal_mem_ball h3)).2 _ (ball_subset_closedBall h1)).mp (hZ0 t h2)

/-- Two continuous zeros that meet once agree everywhere. -/
theorem Heat.path_unique (hg : Heat g 0 0 univ univ) {Z W : ℝ → ℂ}
    (hZ : ContinuousOn Z (Icc t₀ T₁)) (hW : ContinuousOn W (Icc t₀ T₁))
    (hZ0 : ∀ t ∈ Icc t₀ T₁, g t (Z t) = 0) (hW0 : ∀ t ∈ Icc t₀ T₁, g t (W t) = 0)
    (hno : ∀ t ∈ Icc t₀ T₁, (t : ℂ) ∉ Collision g) {T : ℝ} (hT : T ∈ Icc t₀ T₁)
    (he : Z T = W T) : EqOn Z W (Icc t₀ T₁) := by
  haveI : PreconnectedSpace (Icc t₀ T₁) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_Icc
  let A : Set (Icc t₀ T₁) := {x | Z x = W x}
  have hA : IsClopen A := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_restrict.mp hZ)
      (continuousOn_iff_continuous_restrict.mp hW), isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
    obtain ⟨R, ρ, b, hR, hρ, -, hb0, hb, h1⟩ := hg.follow (hZ x x.2) x.2 hZ0 (hno x x.2)
    have hx' : Z x = W x := hx
    have h2 : ∀ᶠ t in 𝓝[Icc t₀ T₁] (x : ℝ), W t = b t := by
      rw [hx'] at hb
      filter_upwards [(hW x x.2).eventually (ball_mem_nhds _ hR), self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℝ) hρ)] with t h1 h2 h3
      exact ((hb t (ofReal_mem_ball h3)).2 _ (ball_subset_closedBall h1)).mp (hW0 t h2)
    have h3 : ∀ᶠ t in 𝓝[Icc t₀ T₁] (x : ℝ), Z t = W t := by
      filter_upwards [h1, h2] with t h h' using h.trans h'.symm
    exact (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_subtype_val,
      Eventually.of_forall fun y : Icc t₀ T₁ ↦ y.2⟩).eventually h3
  have := hA.eq_univ ⟨⟨T, hT⟩, he⟩
  intro t ht
  have h : (⟨t, ht⟩ : Icc t₀ T₁) ∈ A := this ▸ mem_univ _
  exact h

variable {ι κ : Type*} [Fintype ι] {G : ι → ℂ → ℂ → ℂ} {ℓ : ι → ℝ} {Q : κ → ℂ → (ι → ℂ) → ℂ}
  {w : ι → ℂ → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic relations and distinctness persist along the interval. -/
theorem exists_relation (hℓ : ∀ i, 1 ≤ ℓ i) (hG : ∀ i, Tame (G i) t₀ T₁ (ℓ i)) (h01 : t₀ < T₁)
    (ht₀ : 0 < t₀) (hno : ∀ i, ∀ t ∈ Icc t₀ T₁, (t : ℂ) ∉ Collision (G i))
    (hQ : ∀ k s, 0 < s.re → ∀ v, DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ Q k q.1 q.2) (s, v))
    (hw : ∀ i, ContinuousAt (w i) t₀) (hw0 : ∀ i, ∀ᶠ s in 𝓝 (t₀ : ℂ), G i s (w i s) = 0)
    (hQ0 : ∀ k, ∀ᶠ s in 𝓝 (t₀ : ℂ), Q k s (fun i ↦ w i s) = 0) :
    ∃ Z : ι → ℝ → ℂ, (∀ i, ContinuousOn (Z i) (Icc t₀ T₁)) ∧ (∀ i, Z i t₀ = w i t₀) ∧
      (∀ i, ∀ t ∈ Icc t₀ T₁, G i t (Z i t) = 0) ∧
      (∀ k, ∀ t ∈ Ioo t₀ T₁, Q k t (fun i ↦ Z i t) = 0) ∧
      ∀ i j, G i = G j → w i t₀ ≠ w j t₀ → ∀ t ∈ Icc t₀ T₁, Z i t ≠ Z j t := by
  choose Z hZ hZs hZ0 using fun i ↦ (hG i).exists_path (hℓ i) h01.le (hno i)
    ((hw0 i).self_of_nhds)
  refine ⟨Z, hZ, hZs, hZ0, fun k ↦ ?_, fun i j hij hne t ht he ↦ ?_⟩
  · -- the relation is real analytic in time
    have han : AnalyticOnNhd ℝ (fun t : ℝ ↦ Q k t (fun i ↦ Z i t)) (Ioo t₀ T₁) := by
      intro T hT
      choose R ρ b hR hρ hd hb0 hb hev using fun i ↦ (hG i).heat.follow
        (hZ i T (Ioo_subset_Icc_self hT)) (Ioo_subset_Icc_self hT) (hZ0 i)
        (hno i T (Ioo_subset_Icc_self hT))
      have hTre : 0 < (T : ℂ).re := by
        rw [Complex.ofReal_re]
        exact ht₀.trans hT.1
      have hre : ∀ᶠ s in 𝓝 (T : ℂ), 0 < s.re :=
        (Complex.continuous_re.tendsto _).eventually (lt_mem_nhds hTre)
      have hbd : ∀ᶠ s in 𝓝 (T : ℂ), ∀ i, DifferentiableAt ℂ (b i) s :=
        eventually_all.mpr fun i ↦ eventually_of_mem (ball_mem_nhds _ (hρ i)) fun s hs ↦
          (hd i).differentiableAt (isOpen_ball.mem_nhds hs)
      have hψ : AnalyticAt ℂ (fun s : ℂ ↦ Q k s (fun i ↦ b i s)) T := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        filter_upwards [hre, hbd] with s h1 h2
        exact (hQ k s h1 _).comp s (f := fun s : ℂ ↦ (s, fun i ↦ b i s))
          (differentiableAt_id.prodMk (differentiableAt_pi.mpr h2))
      have hψr : AnalyticAt ℝ (fun t : ℝ ↦ Q k t (fun i ↦ b i t)) T :=
        (hψ.restrictScalars (𝕜 := ℝ)).comp (f := fun t : ℝ ↦ (t : ℂ))
          (Complex.ofRealCLM.analyticAt T)
      refine hψr.congr ?_
      have : ∀ᶠ t : ℝ in 𝓝 T, ∀ i, Z i t = b i t := eventually_all.mpr fun i ↦ by
        have := hev i
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hT.1 hT.2)] at this
      filter_upwards [this] with t ht
      simp only [ht]
    -- it vanishes just after the start
    have hstart : ∀ᶠ t : ℝ in 𝓝[Icc t₀ T₁] t₀, Q k t (fun i ↦ Z i t) = 0 := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[Icc t₀ T₁] t₀, ∀ i, Z i t = w i t := eventually_all.mpr fun i ↦ by
        obtain ⟨R, ρ, b, hR, hρ, -, hb0, hb, hev⟩ := (hG i).heat.follow
          (hZ i t₀ (left_mem_Icc.mpr h01.le)) (left_mem_Icc.mpr h01.le) (hZ0 i)
          (hno i t₀ (left_mem_Icc.mpr h01.le))
        have hwt : ∀ᶠ s in 𝓝 (t₀ : ℂ), w i s ∈ ball (Z i t₀) R := by
          rw [hZs i]
          exact (hw i).eventually (ball_mem_nhds _ hR)
        have h2 : ∀ᶠ s in 𝓝 (t₀ : ℂ), w i s = b s := by
          filter_upwards [hwt, hw0 i, ball_mem_nhds _ hρ] with s h1 h2 h3
          exact ((hb s h3).2 _ (ball_subset_closedBall h1)).mp h2
        filter_upwards [hev, mem_nhdsWithin_of_mem_nhds
          ((Complex.continuous_ofReal.tendsto t₀).eventually h2)] with t h3 h4
        exact h3.trans h4.symm
      filter_upwards [h1, mem_nhdsWithin_of_mem_nhds
        ((Complex.continuous_ofReal.tendsto t₀).eventually (hQ0 k))] with t h2 h3
      simpa only [h2] using h3
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] t₀, Q k t (fun i ↦ Z i t) = 0 := by
      have : 𝓝[>] t₀ ≤ 𝓝[Icc t₀ T₁] t₀ := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT h01]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      exact this hstart
    obtain ⟨c, hc, hcs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h2
    rw [mem_Ioi] at hc
    set p := (t₀ + min c T₁) / 2 with hp
    have hm : t₀ < min c T₁ := lt_min hc h01
    have hp1 : p ∈ Ioo t₀ c := ⟨by linarith, by linarith [min_le_left c T₁]⟩
    have hp2 : p ∈ Ioo t₀ T₁ := ⟨by linarith, by linarith [min_le_right c T₁]⟩
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp2
      (eventually_of_mem (Ioo_mem_nhds hp1.1 hp1.2) hcs)
  · have h1 := (hG i).heat.path_unique (hZ i) (hZ j) (hZ0 i) (by rw [hij]; exact hZ0 j) (hno i) ht
      he (left_mem_Icc.mpr h01.le)
    rw [hZs i, hZs j] at h1
    exact hne h1

end MMSE.Bounded
