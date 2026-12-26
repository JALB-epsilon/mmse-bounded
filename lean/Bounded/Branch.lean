import Bounded.Count
import Mathlib.Analysis.Calculus.MeanValue

/-! Zeros as holomorphic branches in time, and their velocity. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I U : Set ℂ} {c t₀ : ℂ} {R : ℝ}

/-- When the number of distinct zeros is locally constant, each zero continues alone, with
constant multiplicity, along a holomorphic branch. -/
theorem Joint.exists_branch (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U)
    (hR : 0 < R) (hU : closedBall c R ⊆ U) (ht₀ : t₀ ∈ I) (hs : ∀ z ∈ sphere c R, g t₀ z ≠ 0)
    (hreg : ∀ᶠ t in 𝓝 t₀, distinctZeros g c R t = distinctZeros g c R t₀) {y : ℂ}
    (hy : y ∈ closedBall c R) (hy0 : g t₀ y = 0) :
    ∃ (m : ℕ) (ε : ℝ) (b : ℂ → ℂ), 0 < m ∧ 0 < ε ∧ closedBall y ε ⊆ ball c R ∧ b t₀ = y ∧
      DifferentiableAt ℂ b t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∃ h : ℂ → ℂ, IsList (g t) U y ε (fun _ : Fin m ↦ b t) h := by
  classical
  obtain ⟨N, ρ, hρ, hρI, -, hlist⟩ := hg.exists_lists hI hUo hR hU ht₀ hs
  obtain ⟨p, h, hl⟩ := hlist t₀ (mem_ball_self hρ)
  set T := Finset.univ.image p with hT
  have hTz {a : ℂ} (ha : a ∈ T) : a ∈ ball c R ∧ g t₀ a = 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨hl.mem i, (hl.zero_iff hU (ball_subset_closedBall (hl.mem i))).mpr ⟨i, rfl⟩⟩
  have hzT {a : ℂ} (ha : a ∈ closedBall c R) (h0 : g t₀ a = 0) : a ∈ T := by
    obtain ⟨i, rfl⟩ := (hl.zero_iff hU ha).mp h0
    exact Finset.mem_image_of_mem p (Finset.mem_univ i)
  -- small separated discs about the distinct zeros
  obtain ⟨ε, hε, hεR, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ a ∈ T, closedBall a ε ⊆ ball c R) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ε < dist a b := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ T, closedBall a ε ⊆ ball c R :=
      (Finset.eventually_all T).mpr fun a ha ↦ by
        obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.mp
          (isOpen_ball.mem_nhds (hTz ha).1)
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        exact (closedBall_subset_closedBall hε.2.le).trans hδs
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ε < dist a b :=
      (Finset.eventually_all T).mpr fun a _ ↦ (Finset.eventually_all T).mpr fun b _ ↦ by
        by_cases hab : a = b
        · exact Eventually.of_forall fun _ h ↦ absurd hab h
        · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr hab))] with ε hε _
          linarith [hε.2]
    obtain ⟨ε, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨ε, h5, h3, h4⟩
  have hεU {a : ℂ} (ha : a ∈ T) : closedBall a ε ⊆ U :=
    (hεR a ha).trans (ball_subset_closedBall.trans hU)
  have hεne {a : ℂ} (ha : a ∈ T) : ∀ z ∈ sphere a ε, g t₀ z ≠ 0 := by
    intro z hz h0
    have hza : dist z a = ε := hz
    have hzT' := hzT (ball_subset_closedBall (hεR a ha (sphere_subset_closedBall hz))) h0
    by_cases hzz : z = a
    · rw [hzz, dist_self] at hza; linarith
    · linarith [hεs z hzT' a ha hzz]
  -- lists in the small discs
  have hloc (a : ℂ) (ha : a ∈ T) := hg.exists_lists hI hUo hε (hεU ha) ht₀ (hεne ha)
  choose! n r hr hrI hrd hrl using hloc
  have hn {a : ℂ} (ha : a ∈ T) : 0 < n a := by
    obtain ⟨q, k, hq⟩ := hrl a ha t₀ (mem_ball_self (hr a ha))
    obtain ⟨i, -⟩ := (hq.zero_iff (hεU ha) (mem_closedBall_self hε.le)).mp (hTz ha).2
    exact i.pos
  have hyT := hzT hy hy0
  -- each small disc contains only one distinct zero
  have hone : ∀ᶠ t in 𝓝 t₀, distinctZeros g y ε t = 1 := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ T, t ∈ ball t₀ (r a) :=
      (Finset.eventually_all T).mpr fun a ha ↦ ball_mem_nhds t₀ (hr a ha)
    filter_upwards [h1, ball_mem_nhds t₀ hρ, hreg] with t ht htρ htd
    obtain ⟨q, k, hq⟩ := hlist t htρ
    rw [hq.distinct_eq hU, hl.distinct_eq hU, ← hT] at htd
    set Z := Finset.univ.image q with hZ
    have hZa {a : ℂ} (ha : a ∈ T) :
        (Z.filter fun z ↦ z ∈ closedBall a ε).card = distinctZeros g a ε t := by
      rw [distinctZeros, ← Set.ncard_coe_finset]
      congr 1
      ext z
      simp only [Finset.coe_filter, mem_setOf_eq, hZ, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hz⟩
        exact ⟨hz, (hq.zero_iff hU (ball_subset_closedBall (hq.mem i))).mpr ⟨i, rfl⟩⟩
      · rintro ⟨hz, h0⟩
        exact ⟨(hq.zero_iff hU (ball_subset_closedBall (hεR a ha hz))).mp h0, hz⟩
    have hge : ∀ a ∈ T, 1 ≤ (Z.filter fun z ↦ z ∈ closedBall a ε).card := by
      intro a ha
      obtain ⟨q', k', hq'⟩ := hrl a ha t (ht a ha)
      rw [hZa ha, hq'.distinct_eq (hεU ha), Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      exact ⟨_, Finset.mem_image_of_mem q' (Finset.mem_univ ⟨0, hn ha⟩)⟩
    have hsum : ∑ a ∈ T, (Z.filter fun z ↦ z ∈ closedBall a ε).card ≤ ∑ _a ∈ T, 1 := by
      rw [← Finset.card_biUnion fun a ha b hb hab ↦ ?_]
      · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ ↦
          Finset.filter_subset _ _)).trans ?_
        rw [htd]; simp
      · refine Finset.disjoint_left.mpr fun z hz hz' ↦ ?_
        have h2 : dist z a ≤ ε := (Finset.mem_filter.mp hz).2
        have h3 : dist z b ≤ ε := (Finset.mem_filter.mp hz').2
        have h4 := dist_triangle_left a b z
        linarith [hεs a ha b hb hab]
    have heq := (Finset.sum_eq_sum_iff_of_le hge).mp (le_antisymm (Finset.sum_le_sum hge) hsum)
    rw [← hZa hyT, ← heq y hyT]
  -- the branch as a mean of the zeros
  let b : ℂ → ℂ := fun t ↦ zeroSum g y ε 1 t / n y
  have hny : (n y : ℂ) ≠ 0 := by exact_mod_cast (hn hyT).ne'
  have hb : ∀ᶠ t in 𝓝 t₀, ∃ h : ℂ → ℂ, IsList (g t) U y ε (fun _ : Fin (n y) ↦ b t) h := by
    filter_upwards [hone, ball_mem_nhds t₀ (hr y hyT)] with t ht htr
    obtain ⟨q, k, hq⟩ := hrl y hyT t htr
    rw [hq.distinct_eq (hεU hyT)] at ht
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ht
    have hqx (i : Fin (n y)) : q i = x := by
      have := Finset.mem_image_of_mem q (Finset.mem_univ i)
      rwa [hx, Finset.mem_singleton] at this
    have hbt : b t = x := by
      simp only [b]
      rw [hq.zeroSum_eq hε hUo (hεU hyT)]
      simp only [hqx, pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_div_cancel_left₀ x hny
    have hqb : q = fun _ ↦ b t := funext fun i ↦ by rw [hqx, hbt]
    exact ⟨k, hqb ▸ hq⟩
  refine ⟨n y, ε, b, hn hyT, hε, hεR y hyT, ?_, ?_, hb⟩
  · obtain ⟨k, hk⟩ := hb.self_of_nhds
    obtain ⟨-, hi⟩ := (hk.zero_iff (hεU hyT) (mem_closedBall_self hε.le)).mp hy0
    exact hi
  · exact ((hrd y hyT 1).differentiableAt (ball_mem_nhds t₀ (hr y hyT))).div_const _

/-- Velocity of a zero along a differentiable branch. -/
theorem Joint.velocity (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U) (ht₀ : t₀ ∈ I)
    {b : ℂ → ℂ} {v : ℂ} (hb : HasDerivAt b v t₀) (hbU : b t₀ ∈ U)
    (h0 : ∀ᶠ t in 𝓝 t₀, g t (b t) = 0) :
    v * deriv (g t₀) (b t₀) = -deriv (fun t ↦ g t (b t₀)) t₀ := by
  set y := b t₀ with hy
  set D := deriv (g t₀) y with hD
  have hgt := ((hg.time y hbU).differentiableAt (hI.mem_nhds ht₀)).hasDerivAt
  -- the difference in space is governed by the space derivative
  have h1 : (fun t ↦ g t (b t) - g t y - D * (b t - y)) =o[𝓝 t₀] fun t ↦ b t - y := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    have hc := ((hg.deriv_space hI hUo).cont.continuousAt
      ((hI.prod hUo).mem_nhds (⟨ht₀, hbU⟩ : (t₀, y) ∈ I ×ˢ U)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Metric.continuousAt_iff'.mp hc η hη).and ((hI.prod hUo).mem_nhds ⟨ht₀, hbU⟩))
    filter_upwards [ball_mem_nhds t₀ hδ, hb.continuousAt.eventually (ball_mem_nhds y hδ)]
      with t ht hbt
    have hmem {z : ℂ} (hz : z ∈ ball y δ) : (t, z) ∈ ball (t₀, y) δ := by
      rw [← ball_prod_same]; exact ⟨ht, hz⟩
    have h2 := (convex_ball y δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z ↦ g t z - D * z) (f' := fun z ↦ deriv (g t) z - D) (C := η) (x := y)
      (y := b t) (fun z hz ↦ by
        have h3 := (hδs _ (hmem hz)).2
        have h4 := ((hg.space t h3.1).differentiableAt (hUo.mem_nhds h3.2)).hasDerivAt
        have h5 := h4.sub ((hasDerivAt_id z).const_mul D)
        rw [mul_one] at h5
        exact h5.hasDerivWithinAt)
      (fun z hz ↦ by
        have h3 := (hδs _ (hmem hz)).1
        rw [dist_eq_norm] at h3
        exact h3.le) (mem_ball_self hδ) hbt
    refine (le_of_eq ?_).trans h2
    congr 1
    ring
  have h2 : (fun t ↦ b t - y) =O[𝓝 t₀] fun t ↦ t - t₀ := hb.isBigO_sub
  have h3 := (h1.trans_isBigO h2)
  have h4 := hb.isLittleO
  have h5 := hgt.isLittleO
  -- the total derivative of zero
  have h6 : (fun t ↦ (t - t₀) * (deriv (fun t ↦ g t y) t₀ + v * D)) =o[𝓝 t₀]
      fun t ↦ t - t₀ := by
    have h7 := (h3.add ((h4.const_mul_left D).add h5)).neg_left
    refine h7.congr' ?_ EventuallyEq.rfl
    have hy0 : g t₀ y = 0 := h0.self_of_nhds
    filter_upwards [h0] with t ht
    rw [ht, hy0]
    simp only [smul_eq_mul, ← hy]
    ring
  have h8 : deriv (fun t ↦ g t y) t₀ + v * D = 0 := by
    have h9 : HasDerivAt (fun t ↦ (t - t₀) * (deriv (fun t ↦ g t y) t₀ + v * D)) 0 t₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simpa using h6
    have h10 := (((hasDerivAt_id t₀).sub_const t₀).mul_const
      (deriv (fun t ↦ g t y) t₀ + v * D)).unique h9
    simpa using h10
  linear_combination h8

end MMSE.Bounded
