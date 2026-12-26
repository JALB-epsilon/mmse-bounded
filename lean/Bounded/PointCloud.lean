import Bounded.HeatCloud
import Bounded.Residue

/-! The projected zeros of a function that is holomorphic in time and space, with their
branches and principal parts outside finitely many times. Zeros may be multiple. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ t₀ t₁ M J Φ b : ℝ} {N : ℕ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}

/-- Points with the right multiplicities and the right number form a complete list. -/
theorem IsList.sum_of_orders {G h : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {n : ℕ} {p q : Fin n → ℂ}
    (hl : IsList G U c R p h) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (hq : ∀ i, q i ∈ closedBall c R)
    (hord : ∀ i, analyticOrderAt G (q i) = ((Finset.univ.filter fun j ↦ q j = q i).card : ℕ∞))
    (ψ : ℂ → ℝ) : ∑ i, ψ (q i) = ∑ i, ψ (p i) := by
  classical
  have h1 (i : Fin n) : (Finset.univ.filter fun j ↦ q j = q i).card =
      (Finset.univ.filter fun j ↦ p j = q i).card :=
    ENat.coe_inj.mp ((hord i).symm.trans (hl.order_eq hUo hU (hq i)))
  have h2 : Finset.univ.image q ⊆ Finset.univ.image p := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    have h3 : 0 < (Finset.univ.filter fun j ↦ p j = q i).card := by
      rw [← h1]; exact Finset.card_pos.mpr ⟨i, by simp⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h3
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
  have hc (r : Fin n → ℂ) : ∑ z ∈ Finset.univ.image r,
      (Finset.univ.filter fun j ↦ r j = z).card = n := by
    rw [← Finset.card_eq_sum_card_image]; simp
  have h4 : ∀ z ∈ Finset.univ.image q, (Finset.univ.filter fun j ↦ q j = z).card =
      (Finset.univ.filter fun j ↦ p j = z).card := fun z hz ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact h1 i
  have h5 : Finset.univ.image q = Finset.univ.image p := by
    refine h2.antisymm fun z hz ↦ by_contra fun hzq ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    have h6 := Finset.sum_lt_sum_of_subset (f := fun z ↦ (Finset.univ.filter fun j ↦ p j = z).card)
      h2 hz hzq (Finset.card_pos.mpr ⟨i, by simp⟩) fun _ _ _ ↦ Nat.zero_le _
    rw [hc p, ← Finset.sum_congr rfl h4, hc q] at h6
    exact lt_irrefl _ h6
  rw [Finset.sum_comp ψ q, Finset.sum_comp ψ p, ← h5]
  exact Finset.sum_congr rfl fun z hz ↦ by rw [h4 z hz]

/-- The principal part data of `g` at the time `t` and the point `w`, for a zero of
multiplicity `m` moving with velocity `v`. -/
def Principal (g : ℂ → ℂ → ℂ) (t w : ℂ) (m : ℕ) (v : ℂ) : Prop :=
  ∃ δ e : ℂ → ℂ, AnalyticAt ℂ δ w ∧ AnalyticAt ℂ e w ∧ δ w ≠ 0 ∧
    (∀ᶠ z in 𝓝 w, g t z = (z - w) ^ m * δ z) ∧
    (∀ᶠ z in 𝓝 w, (z - w) * deriv (fun s ↦ g s z) t = (z - w) ^ m * e z) ∧
    e w = -(m * v) * δ w

/-- Branches of the zeros at a regular time. -/
theorem Joint.exists_labels {R t : ℝ} {n : ℕ} {y : Fin n → ℂ} {h : ℂ → ℂ}
    (hg : Joint g I (ball c ρ₂)) (hI : IsOpen I) (ht : (t : ℂ) ∈ I) (hR : 0 < R) (hR2 : R < ρ₂)
    (hs : ∀ z ∈ sphere c R, g t z ≠ 0)
    (hreg : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), distinctZeros g c R s = distinctZeros g c R t)
    (hy : IsList (g t) (ball c ρ₂) c R y h) :
    ∃ β : ℂ → ℂ → ℂ, (∀ i, β (y i) t = y i) ∧ (∀ i, DifferentiableAt ℂ (β (y i)) t) ∧
      (∀ᶠ s : ℂ in 𝓝 (t : ℂ), ∀ (y' : Fin n → ℂ) (h' : ℂ → ℂ),
        IsList (g s) (ball c ρ₂) c R y' h' → ∀ ψ : ℂ → ℝ, ∑ i, ψ (β (y i) s) = ∑ i, ψ (y' i)) ∧
      ∀ w ∈ closedBall c R, Principal g t w (Finset.univ.filter fun i ↦ y i = w).card
        (deriv (β w) t) := by
  classical
  have hU : closedBall c R ⊆ ball c ρ₂ := closedBall_subset_ball hR2
  have hyr (i : Fin n) := ball_subset_closedBall (hy.mem i)
  have hbr (w : ℂ) (hw : w ∈ closedBall c R ∧ g t w = 0) :=
    hg.exists_branch hI isOpen_ball hR hU ht hs hreg hw.1 hw.2
  choose! m ε β hm hε hεR hβ0 hβ hβl using hbr
  have hyz (i : Fin n) : y i ∈ closedBall c R ∧ g t (y i) = 0 :=
    ⟨hyr i, (hy.zero_iff hU (hyr i)).mpr ⟨i, rfl⟩⟩
  have hεU {w : ℂ} (hw : w ∈ closedBall c R ∧ g t w = 0) : closedBall w (ε w) ⊆ ball c ρ₂ :=
    (hεR w hw).trans (ball_subset_closedBall.trans hU)
  -- the multiplicity of a branch
  have hmult {w : ℂ} (hw : w ∈ closedBall c R ∧ g t w = 0) :
      m w = (Finset.univ.filter fun i ↦ y i = w).card := by
    obtain ⟨k, hk⟩ := (hβl w hw).self_of_nhds
    have h1 := hk.order_eq isOpen_ball (hεU hw) (mem_closedBall_self (hε w hw).le)
    rw [hy.order_eq isOpen_ball hU hw.1] at h1
    have h2 := ENat.coe_inj.mp h1
    rw [h2, hβ0 w hw]
    simp
  refine ⟨β, fun i ↦ hβ0 _ (hyz i), fun i ↦ hβ _ (hyz i), ?_, fun w hw ↦ ?_⟩
  · have hcont (i : Fin n) : ContinuousAt (β (y i)) t := (hβ _ (hyz i)).continuousAt
    have e1 : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), ∀ i j, y i ≠ y j → β (y i) s ≠ β (y j) s := by
      refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
      by_cases hij : y i = y j
      · exact Eventually.of_forall fun _ h ↦ absurd hij h
      · have : β (y i) t ≠ β (y j) t := by rwa [hβ0 _ (hyz i), hβ0 _ (hyz j)]
        filter_upwards [((hcont i).tendsto.sub (hcont j).tendsto).eventually_ne
          (sub_ne_zero.mpr this)] with s hs _ using sub_ne_zero.mp hs
    have e2 : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), ∀ i, ∃ k : ℂ → ℂ, IsList (g s) (ball c ρ₂) (y i) (ε (y i))
        (fun _ : Fin (m (y i)) ↦ β (y i) s) k :=
      eventually_all.mpr fun i ↦ hβl _ (hyz i)
    filter_upwards [e1, e2] with s h1 h2 y' h' hy' ψ
    have hin (i : Fin n) : β (y i) s ∈ closedBall (y i) (ε (y i)) := by
      obtain ⟨k, hk⟩ := h2 i
      exact ball_subset_closedBall (hk.mem ⟨0, hm _ (hyz i)⟩)
    refine hy'.sum_of_orders isOpen_ball hU
      (fun i ↦ ball_subset_closedBall (hεR _ (hyz i) (hin i))) (fun i ↦ ?_) ψ
    obtain ⟨k, hk⟩ := h2 i
    rw [hk.order_eq isOpen_ball (hεU (hyz i)) (hin i)]
    have h3 : (Finset.univ.filter fun j ↦ β (y j) s = β (y i) s) =
        Finset.univ.filter fun j ↦ y j = y i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by_contra fun hne ↦ h1 j i hne h, fun h ↦ by rw [h]⟩
    rw [h3, ← hmult (hyz i)]
    simp
  · by_cases h0 : g t w = 0
    · have hw' : w ∈ closedBall c R ∧ g t w = 0 := ⟨hw, h0⟩
      rw [← hmult hw']
      exact hg.exists_residue hI isOpen_ball ht (hε w hw') (hεU hw') (hβ0 w hw') (hβ w hw')
        (hβl w hw')
    · have hc : (Finset.univ.filter fun i ↦ y i = w).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i - rfl
        exact h0 (hyz i).2
      have hwU := isOpen_ball.mem_nhds (hU hw)
      rw [hc]
      refine ⟨g t, fun z ↦ (z - w) * deriv (fun s ↦ g s z) t, (hg.space t ht).analyticAt hwU,
        (analyticAt_id.sub analyticAt_const).mul
          (((hg.deriv_time hI isOpen_ball).space t ht).analyticAt hwU), h0,
        Eventually.of_forall fun z ↦ by simp, Eventually.of_forall fun z ↦ by simp, by simp⟩

/-- The list of projected zeros, with branches at regular times. -/
theorem Joint.exists_points (hg : Joint g I (ball c ρ₂)) (hI : IsOpen I)
    (hsub : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) (h0 : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂)
    (hrep : ∀ t ∈ Icc t₀ t₁, Represented (g t) c ρ₂ N b)
    (hφ : Coordinate φ L c ρ₁ M J Φ) :
    ∃ (x : ℝ → Fin N → ℝ) (E : Set ℝ), E.Finite ∧ ListContinuous x (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ i, |x t i| ≤ Φ) ∧
      ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ (R : ℝ) (n : ℕ) (y : Fin n → ℂ) (h : ℂ → ℂ) (β : ℂ → ℂ → ℂ),
        n ≤ N ∧ ρ₁ < R ∧ R < ρ₂ ∧ IsList (g t) (ball c ρ₂) c R y h ∧
        (∀ z, dist z c ≤ ρ₁ → ‖logDeriv h z‖ ≤ b + 2 * N / (ρ₂ - ρ₁)) ∧
        Relabels (fun s ↦ pad N 0 fun i ↦ φ (β (y i) s)) x t ∧
        (∀ i, β (y i) t = y i) ∧ (∀ i, DifferentiableAt ℂ (β (y i)) t) ∧
        ∀ w ∈ closedBall c R, Principal g t w (Finset.univ.filter fun i ↦ y i = w).card
          (deriv (β w) t) := by
  classical
  set ρ₃ := (ρ₁ + ρ₂) / 2 with hρ₃
  have h13 : ρ₁ < ρ₃ := by linarith
  have h32 : ρ₃ < ρ₂ := by linarith
  have hB : (N : ℝ) / (ρ₃ - ρ₁) = 2 * N / (ρ₂ - ρ₁) := by
    rw [hρ₃, show (ρ₁ + ρ₂) / 2 - ρ₁ = (ρ₂ - ρ₁) / 2 by ring, div_div_eq_mul_div, mul_comm]
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound c)
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hφ.deriv z).continuousAt
  have hrad : ∀ t ∈ Icc t₀ t₁, ∃ R ∈ Ioo ρ₃ ρ₂, ∀ z ∈ sphere c R, g t z ≠ 0 :=
    fun t ht ↦ (hrep t ht).exists_radius h32 le_rfl
  choose! R hRm hRs using hrad
  have hlist (t : ℝ) : ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), t ∈ Icc t₀ t₁ →
      n ≤ N ∧ IsList (g t) (ball c ρ₂) c (R t) p h := by
    by_cases ht : t ∈ Icc t₀ t₁
    · obtain ⟨n, p, h, hn, hl, -⟩ := (hrep t ht).list h13 (hRm t ht).1 (hRm t ht).2 (hRs t ht)
      exact ⟨n, p, h, fun _ ↦ ⟨hn, hl⟩⟩
    · exact ⟨0, Fin.elim0, id, fun h ↦ absurd h ht⟩
  choose n p h hl using hlist
  let x : ℝ → Fin N → ℝ := fun t ↦ pad N 0 fun i ↦ φ (p t i)
  have hsame {t : ℝ} (ht : t ∈ Icc t₀ t₁) {r : ℝ} (hr : r ∈ Ioo ρ₃ ρ₂) {m : ℕ} {y : Fin m → ℂ}
      {k : ℂ → ℂ} (hm : m ≤ N) (hy : IsList (g t) (ball c ρ₂) c r y k) :
      SameList (x t) (pad N 0 fun i ↦ φ (y i)) :=
    sameList_pad hφ (hl t ht).2 hy (h13.trans (hRm t ht).1) (hRm t ht).2 (h13.trans hr.1) hr.2
      (hl t ht).1 hm
  refine ⟨x, {t ∈ Icc t₀ t₁ | ¬Regular g c ρ₃ ρ₂ t},
    finite_irregular hg hI (by linarith) hsub fun t ht ↦ ⟨R t, hRm t ht, hRs t ht⟩, ?_, ?_, ?_⟩
  · intro ψ hψ t ht
    rw [Metric.continuousWithinAt_iff']
    intro η hη
    have hU : closedBall c (R t) ⊆ ball c ρ₂ := closedBall_subset_ball (hRm t ht).2
    have hR0 : 0 < R t := by linarith [(hRm t ht).1]
    obtain ⟨M', hM'⟩ := hg.sum_near hI isOpen_ball hR0 hU (hsub t ht) (hRs t ht)
      (ψ := fun z ↦ ψ (φ z) - ψ 0) ((hψ.comp hφc).sub continuous_const)
      (show 0 < η / 3 by positivity)
    have hne := hg.eventually_ne hI isOpen_ball hU (hsub t ht) (hRs t ht)
    have hnear {s : ℝ} (hs : s ∈ Icc t₀ t₁)
        (h1 : ∀ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), IsList (g s) (ball c ρ₂) c (R t) p h →
          |∑ i, (ψ (φ (p i)) - ψ 0) - M'| ≤ η / 3)
        (h2 : ∀ z ∈ sphere c (R t), g s z ≠ 0) :
        |∑ i, ψ (x s i) - (N * ψ 0 + M')| ≤ η / 3 := by
      obtain ⟨m, y, k, hm, hy, -⟩ := (hrep s hs).list h13 (hRm t ht).1 (hRm t ht).2 h2
      rw [hsame hs (hRm t ht) hm hy ψ, sum_pad hm, add_sub_add_left_eq_sub]
      exact h1 m y k hy
    have h3 := hnear ht hM'.self_of_nhds (hRs t ht)
    have h4 := (Complex.continuous_ofReal.tendsto t).eventually (hM'.and hne)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with s hs hsI
    have h5 := hnear hsI hs.1 hs.2
    rw [Real.dist_eq]
    calc _ = |(∑ i, ψ (x s i) - (N * ψ 0 + M')) - (∑ i, ψ (x t i) - (N * ψ 0 + M'))| := by
          congr 1; ring
      _ ≤ η / 3 + η / 3 := (abs_sub _ _).trans (add_le_add h5 h3)
      _ < η := by linarith
  · intro t _ i
    simp only [x, pad]
    split_ifs
    · exact hφ.bound _
    · simpa using hΦ
  · intro t ht hE
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨r, hr, hrs, hreg⟩ : Regular g c ρ₃ ρ₂ t := by
      by_contra hcon; exact hE ⟨htI, hcon⟩
    have hU : closedBall c r ⊆ ball c ρ₂ := closedBall_subset_ball hr.2
    have hr0 : 0 < r := by linarith [hr.1]
    obtain ⟨m, y, k, hm, hy, hk⟩ := (hrep t htI).list h13 hr.1 hr.2 hrs
    obtain ⟨β, hβ0, hβ, hβs, hβp⟩ := hg.exists_labels hI (hsub t htI) hr0 hr.2 hrs hreg hy
    refine ⟨r, m, y, k, β, hm, h13.trans hr.1, hr.2, hy, fun z hz ↦ hB ▸ hk z hz, ?_, hβ0, hβ,
      hβp⟩
    obtain ⟨n', ρ, hρ0, -, -, hlists⟩ :=
      hg.exists_lists hI isOpen_ball hr0 hU (hsub t htI) hrs
    have hn' : n' = m := by
      obtain ⟨y', k', hy'⟩ := hlists t (mem_ball_self hρ0)
      have := hy'.sum_eq hy isOpen_ball hU subset_rfl (fun _ ↦ 1)
        fun i hi ↦ absurd (ball_subset_closedBall (hy'.mem i)) hi
      simpa using this
    subst hn'
    have e1 := (Complex.continuous_ofReal.tendsto t).eventually
      (hβs.and (ball_mem_nhds (t : ℂ) hρ0))
    filter_upwards [e1, Icc_mem_nhds ht.1 ht.2] with s ⟨h1, hsρ⟩ hsI ψ
    obtain ⟨y', k', hy'⟩ := hlists s hsρ
    rw [hsame hsI hr hm hy' ψ, sum_pad hm, sum_pad hm]
    congr 1
    exact h1 y' k' hy' fun z ↦ ψ (φ z) - ψ 0

end MMSE.Bounded
