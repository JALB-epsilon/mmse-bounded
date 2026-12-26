import Bounded.NoEscape
import Bounded.Path
import Mathlib.Topology.Compactness.Lindelof

/-! Collision times form a countable set, so almost every line parallel to the time axis avoids
them. Along such a line every zero continues for all times. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {T₀ T₁ L : ℝ}

/-- Times with a multiple zero. -/
def Collision (g : ℂ → ℂ → ℂ) : Set ℂ := {s | ∃ z, g s z = 0 ∧ deriv (g s) z = 0}

/-- A circle without zeros, of arbitrarily large radius. -/
theorem exists_clear {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∃ z, G z ≠ 0) (r : ℝ) :
    ∃ R, r < R ∧ 0 < R ∧ ∀ z ∈ sphere (0 : ℂ) R, G z ≠ 0 := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨R, hR, h⟩ := exists_radius_of_ne (c := 0) (ρ₁ := max r 0)
    (ρ₂ := max (max r 0) ‖w‖ + 1) hG.differentiableOn
    (by linarith [le_max_left (max r 0) ‖w‖])
    ⟨w, by rw [mem_ball_zero_iff]; linarith [le_max_right (max r 0) ‖w‖], hw⟩
  exact ⟨R, (le_max_left _ _).trans_lt hR.1, (le_max_right _ _).trans_lt hR.1, h⟩

/-- A simple zero moves holomorphically and alone. -/
theorem Joint.exists_holomorphic {I U : Set ℂ} (hg : Joint g I U) (hI : IsOpen I)
    (hUo : IsOpen U) {t₀ y : ℂ} (ht₀ : t₀ ∈ I) (hy : y ∈ U) (h0 : g t₀ y = 0)
    (h1 : deriv (g t₀) y ≠ 0) :
    ∃ (R ρ : ℝ) (b : ℂ → ℂ), 0 < R ∧ 0 < ρ ∧ ball t₀ ρ ⊆ I ∧ DifferentiableOn ℂ b (ball t₀ ρ) ∧
      b t₀ = y ∧ ∀ t ∈ ball t₀ ρ, b t ∈ ball y R ∧
        ∀ z ∈ closedBall y R, g t z = 0 ↔ z = b t := by
  have hd : HasDerivAt (g t₀) (deriv (g t₀) y) y :=
    ((hg.space t₀ ht₀).differentiableAt (hUo.mem_nhds hy)).hasDerivAt
  have h2 := hd.eventually_ne (c := 0) h1
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.eventually_iff.mp (h2.and (hUo.mem_nhds hy))
  have hU : closedBall y R ⊆ U := fun z hz ↦ (hball hz).2
  have hs : ∀ z ∈ sphere y R, g t₀ z ≠ 0 := fun z hz ↦
    (hball (sphere_subset_closedBall hz)).1 (ne_of_mem_sphere hz hR.ne')
  obtain ⟨N, ρ, hρ, hρI, hsum, hlist⟩ := hg.exists_lists hI hUo hR hU ht₀ hs
  obtain ⟨p, h, hl⟩ := hlist t₀ (mem_ball_self hρ)
  have hp (i : Fin N) : p i = y := by
    by_contra hne
    have hm := ball_subset_closedBall (hl.mem i)
    exact (hball hm).1 hne ((hl.zero_iff hU hm).mpr ⟨i, rfl⟩)
  have hpe : p = fun _ ↦ y := funext hp
  have hN : N = 1 := by
    rcases Nat.lt_trichotomy N 1 with h3 | h3 | h3
    · obtain ⟨i, -⟩ := (hl.zero_iff hU (mem_closedBall_self hR.le)).mp h0
      exact absurd i.2 (by omega)
    · exact h3
    · rw [hpe] at hl
      have := (hl.iteratedDeriv_const hUo hU (mem_ball_self hR)).1 1 h3
      rw [iteratedDeriv_one] at this
      exact absurd this h1
  subst hN
  refine ⟨R, ρ, zeroSum g y R 1, hR, hρ, hρI, hsum 1, ?_, fun t ht ↦ ?_⟩
  · rw [hl.zeroSum_eq hR hUo hU]
    simp [hp]
  · obtain ⟨q, k, hq⟩ := hlist t ht
    have e : zeroSum g y R 1 t = q 0 := by
      rw [hq.zeroSum_eq hR hUo hU]
      simp
    rw [e]
    refine ⟨hq.mem 0, fun z hz ↦ ?_⟩
    rw [hq.zero_iff hU hz]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
    · rintro rfl
      exact ⟨0, rfl⟩

/-- Collisions happen at countably many complex times. -/
theorem Heat.countable_collision (hg : Heat g 0 0 univ univ) (hne : ∀ s, ∃ z, g s z ≠ 0) :
    (Collision g).Countable := by
  have key (n : ℕ) :
      {s | ∃ z ∈ closedBall (0 : ℂ) n, g s z = 0 ∧ deriv (g s) z = 0}.Countable := by
    have hloc (s₀ : ℂ) : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ →
        ¬∃ z ∈ closedBall (0 : ℂ) n, g s z = 0 ∧ deriv (g s) z = 0 := by
      obtain ⟨R, hRn, hR, hs⟩ := exists_clear
        (differentiableOn_univ.mp (hg.joint.space s₀ (mem_univ _))) (hne s₀) n
      obtain ⟨d, hd⟩ := hg.joint.eventually_distinct isOpen_univ isOpen_univ hR
        (subset_univ _) (mem_univ s₀) hs
      have h1 := (eventually_nhdsNE_eventually_nhds_iff.mpr hd).and hd
      have h2 := (hg.joint.eventually_ne isOpen_univ isOpen_univ (subset_univ _)
        (mem_univ s₀) hs).filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
      have h3 := h1.and h2
      rw [eventually_nhdsWithin_iff] at h3
      filter_upwards [h3] with s hs' hss
      rintro ⟨z, hz, hz0, hz1⟩
      have h4 := hs' hss
      exact (hg.exists_motion isOpen_univ isOpen_univ hR (subset_univ _) (mem_univ s) h4.2
        (h4.1.1.mono fun u hu ↦ hu.trans h4.1.2.symm)
        (closedBall_subset_closedBall hRn.le hz) hz0).1 hz1
    obtain ⟨S, hS, hcov⟩ := TopologicalSpace.countable_cover_nhds hloc
    refine hS.mono fun s hs ↦ ?_
    have : s ∈ ⋃ x ∈ S, {s | s ≠ x →
        ¬∃ z ∈ closedBall (0 : ℂ) n, g s z = 0 ∧ deriv (g s) z = 0} := by
      rw [hcov]
      trivial
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, hsx⟩ := this
    by_contra hcon
    exact hsx (fun h ↦ hcon (h ▸ hx)) hs
  refine (countable_iUnion key).mono ?_
  rintro s ⟨z, h0, h1⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  exact mem_iUnion.mpr ⟨n, z, by simpa using hn, h0, h1⟩

/-- Two continuous pieces joined at a common value. -/
theorem exists_joined {P : ℝ → ℂ → Prop} {Z b : ℝ → ℂ} {t₀ t₁ t₂ : ℝ} (h01 : t₀ ≤ t₁)
    (h12 : t₁ ≤ t₂) (hZ : ContinuousOn Z (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₁ t₂))
    (he : Z t₁ = b t₁) (hZP : ∀ t ∈ Icc t₀ t₁, P t (Z t)) (hbP : ∀ t ∈ Icc t₁ t₂, P t (b t)) :
    ∃ W : ℝ → ℂ, ContinuousOn W (Icc t₀ t₂) ∧ (∀ t ∈ Icc t₀ t₁, W t = Z t) ∧
      ∀ t ∈ Icc t₀ t₂, P t (W t) := by
  classical
  let W : ℝ → ℂ := fun t ↦ if t ≤ t₁ then Z t else b t
  have hW1 : EqOn W Z (Icc t₀ t₁) := fun t ht ↦ if_pos ht.2
  have hW2 : EqOn W b (Icc t₁ t₂) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, ← he]
      exact if_pos le_rfl
    · exact if_neg (not_le.mpr h)
  refine ⟨W, ?_, hW1, fun t ht ↦ ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h01 h12]
    exact (hZ.congr hW1).union_of_isClosed (hb.congr hW2) isClosed_Icc isClosed_Icc
  · rcases le_total t t₁ with h | h
    · rw [hW1 ⟨ht.1, h⟩]
      exact hZP t ⟨ht.1, h⟩
    · rw [hW2 ⟨h, ht.2⟩]
      exact hbP t ⟨h, ht.2⟩

theorem ofReal_mem_ball {t τ ρ : ℝ} (ht : t ∈ ball τ ρ) : (t : ℂ) ∈ ball (τ : ℂ) ρ := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  exact ht

/-- Without collisions a zero continues over the whole interval. -/
theorem Tame.exists_path (hL : 1 ≤ L) (hg : Tame g T₀ T₁ L) (h01 : T₀ ≤ T₁)
    (hno : ∀ t ∈ Icc T₀ T₁, (t : ℂ) ∉ Collision g) {y : ℂ} (hy : g T₀ y = 0) :
    ∃ Z : ℝ → ℂ, ContinuousOn Z (Icc T₀ T₁) ∧ Z T₀ = y ∧ ∀ t ∈ Icc T₀ T₁, g t (Z t) = 0 := by
  obtain ⟨R, hR1, hbd⟩ := exists_bound hL T₀ T₁ ‖y‖
  let S : Set ℝ := {t ∈ Icc T₀ T₁ | ∃ Z : ℝ → ℂ, ContinuousOn Z (Icc T₀ t) ∧ Z T₀ = y ∧
    ∀ s ∈ Icc T₀ t, g s (Z s) = 0}
  have hS0 : T₀ ∈ S := ⟨left_mem_Icc.mpr h01, fun _ ↦ y, continuousOn_const, rfl, fun s hs ↦ by
    rw [Icc_self, mem_singleton_iff] at hs
    rw [hs, hy]⟩
  have hSb : BddAbove S := ⟨T₁, fun t ht ↦ ht.1.2⟩
  set τ := sSup S with hτ
  have hτm : τ ∈ Icc T₀ T₁ := ⟨le_csSup hSb hS0, csSup_le ⟨_, hS0⟩ fun t ht ↦ ht.1.2⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup ⟨_, hS0⟩ hSb
  choose hum Z hZc hZ0 hZ using huS
  have hwb (n : ℕ) : Z n (u n) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff]
    exact hbd g (u n) (Z n) hg (hum n).2 (hZc n) (hZ n) (by rw [hZ0]) _
      (right_mem_Icc.mpr (hum n).1)
  obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hwb
  have huφ : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 τ) := hu.comp hφ.tendsto_atTop
  have hcont : Continuous fun q : ℂ × ℂ ↦ g q.1 q.2 := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hg.heat.joint.cont
  have hwz : g τ w = 0 := by
    have h1 : Tendsto (fun n ↦ g (u (φ n)) (Z (φ n) (u (φ n)))) atTop (𝓝 (g τ w)) :=
      (hcont.tendsto (τ, w)).comp
        (((Complex.continuous_ofReal.tendsto τ).comp huφ).prodMk_nhds hw)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (hZ (φ n) _ (right_mem_Icc.mpr (hum (φ n)).1)).symm
  have hsimple : deriv (g τ) w ≠ 0 := fun h ↦ hno τ hτm ⟨w, hwz, h⟩
  obtain ⟨ε, ρ, b, hε, hρ, -, hbd', -, hb⟩ := hg.heat.joint.exists_holomorphic isOpen_univ
    isOpen_univ (mem_univ _) (mem_univ _) hwz hsimple
  obtain ⟨n, hn1, hn2⟩ := ((huφ.eventually (ball_mem_nhds τ hρ)).and
    (hw.eventually (ball_mem_nhds w hε))).exists
  -- every later time in the small interval can be reached
  have hmem {t : ℝ} (ht : t ∈ ball τ ρ) : (t : ℂ) ∈ ball (τ : ℂ) ρ := ofReal_mem_ball ht
  replace hn1 : u (φ n) ∈ ball τ ρ := hn1
  have hreach (t : ℝ) (ht : t ∈ ball τ ρ) (h1 : u (φ n) ≤ t) (h2 : t ≤ T₁) : t ∈ S := by
    have hsub : Icc (u (φ n)) t ⊆ ball τ ρ := by
      rw [Real.ball_eq_Ioo] at ht hn1 ⊢
      exact Icc_subset_Ioo hn1.1 ht.2
    obtain ⟨W, hW, hWZ, hW0⟩ := exists_joined (P := fun t z ↦ g t z = 0) (b := fun s ↦ b s)
      (hum (φ n)).1 h1 (hZc (φ n))
      (hbd'.continuousOn.comp Complex.continuous_ofReal.continuousOn fun s hs ↦ hmem (hsub hs))
      (((hb _ (hmem hn1)).2 _ (ball_subset_closedBall hn2)).mp
        (hZ (φ n) _ (right_mem_Icc.mpr (hum (φ n)).1))) (hZ (φ n))
      fun s hs ↦ ((hb _ (hmem (hsub hs))).2 _
        (ball_subset_closedBall (hb _ (hmem (hsub hs))).1)).mpr rfl
    exact ⟨⟨(hum (φ n)).1.trans h1, h2⟩, W, hW,
      (hWZ _ (left_mem_Icc.mpr (hum (φ n)).1)).trans (hZ0 _), hW0⟩
  have hun : u (φ n) ≤ τ := le_csSup hSb ⟨hum (φ n), Z (φ n), hZc _, hZ0 _, hZ _⟩
  have hτS : τ ∈ S := hreach τ (mem_ball_self hρ) hun hτm.2
  have hend : τ = T₁ := by
    by_contra hlt
    have hlt' : τ < T₁ := lt_of_le_of_ne hτm.2 hlt
    set t := min T₁ (τ + ρ / 2) with ht
    have h1 : τ < t := lt_min hlt' (by linarith)
    have h2 : t ∈ S := hreach t (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, (min_le_right _ _).trans_lt (by linarith)⟩) (hun.trans h1.le)
      (min_le_left _ _)
    exact absurd (le_csSup hSb h2) (not_le.mpr h1)
  rw [hend] at hτS
  exact hτS.2

end MMSE.Bounded
