import Bounded.ZeroCloud

/-! The projected zeros of a solution of the heat equation form a list that is continuous in
time and has pair interactions outside finitely many times. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} {I : Set ℂ} {c : ℂ} {ρ₁ ρ₂ t₀ t₁ M J Φ b : ℝ} {N : ℕ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}

theorem sum_pad_zero {E : Type*} [AddCommMonoid E] {N n : ℕ} (hn : n ≤ N) (y : Fin n → E) :
    ∑ i, pad N 0 y i = ∑ j, y j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Fin.sum_univ_add]
  have h1 (i : Fin n) : pad (n + m) 0 y (Fin.castAdd m i) = y i := by simp [pad]
  have h2 (i : Fin m) : pad (n + m) 0 y (Fin.natAdd n i) = 0 := by simp [pad]
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

/-- A list whose zeros are simple has no repetition. -/
theorem IsList.injective {G h : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {n : ℕ} {p : Fin n → ℂ}
    (hl : IsList G U c R p h) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (hG : DifferentiableOn ℂ G U) (hs : ∀ i, deriv G (p i) ≠ 0) : Function.Injective p := by
  classical
  intro i j hij
  by_contra hne
  have hi := ball_subset_closedBall (hl.mem i)
  have h1 := hl.order_eq hUo hU hi
  have h2 : 1 < (Finset.univ.filter fun k ↦ p k = p i).card :=
    Finset.one_lt_card.mpr ⟨i, by simp, j, by simp [hij], hne⟩
  have h3 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (hG.analyticAt (hUo.mem_nhds (hU hi))) (n := 2)).mp (by
      rw [h1]; exact ENat.coe_le_coe.mpr h2) 1 one_lt_two
  rw [iteratedDeriv_one] at h3
  exact hs i h3

/-- Distinct zeros in the right number form a complete list. -/
theorem IsList.sum_of_zeros {G h : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {n : ℕ} {p y : Fin n → ℂ}
    (hl : IsList G U c R p h) (hU : closedBall c R ⊆ U) (hy : Function.Injective y)
    (hyR : ∀ i, y i ∈ closedBall c R) (hy0 : ∀ i, G (y i) = 0) (ψ : ℂ → ℝ) :
    ∑ i, ψ (y i) = ∑ i, ψ (p i) := by
  classical
  have h1 : Finset.univ.image y ⊆ Finset.univ.image p := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj⟩ := (hl.zero_iff hU (hyR i)).mp (hy0 i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have h2 : (Finset.univ.image y).card = n := by
    rw [Finset.card_image_of_injective _ hy]; simp
  have h3 : (Finset.univ.image p).card ≤ n := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := p)
  have h4 := Finset.eq_of_subset_of_card_le h1 (h3.trans h2.ge)
  have h5 : Function.Injective p := by
    have h6 := Finset.card_image_iff.mp (show (Finset.univ.image p).card = Finset.univ.card by
      rw [← h4, h2]; simp)
    exact fun _ _ h ↦ h6 (by simp) (by simp) h
  rw [← Finset.sum_image (f := ψ) (g := y) fun _ _ _ _ h ↦ hy h, h4,
    Finset.sum_image fun _ _ _ _ h ↦ h5 h]

/-- The list of projected zeros. -/
theorem Heat.exists_cloud (hg : Heat g a a₀ I (ball c ρ₂)) (hI : IsOpen I)
    (hsub : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I) (h0 : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂) (hb0 : 0 ≤ b)
    (hrep : ∀ t ∈ Icc t₀ t₁, Represented (g t) c ρ₂ N b)
    (hφ : Coordinate φ L c ρ₁ M J Φ) :
    ∃ (x : ℝ → Fin N → ℝ) (E : Set ℝ), E.Finite ∧ ListContinuous x (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ i, |x t i| ≤ Φ) ∧
      (∀ t ∈ Icc t₀ t₁, ∃ (R : ℝ) (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), n ≤ N ∧ ρ₁ < R ∧ R < ρ₂ ∧
        IsList (g t) (ball c ρ₂) c R p h ∧ x t = pad N 0 (fun i ↦ φ (p i)) ∧
        ∀ z, dist z c ≤ ρ₁ → ‖logDeriv h z‖ ≤ b + 2 * N / (ρ₂ - ρ₁)) ∧
      ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ (q : ℝ → Fin N → ℝ) (z d : Fin N → ℂ) (F : Fin N → Fin N → ℂ),
        Relabels q x t ∧ (∀ i, q t i = φ (z i)) ∧ (∀ i, ‖d i‖ ≤ b + 2 * N / (ρ₂ - ρ₁)) ∧
        (∀ i j, F i j = -F j i) ∧ (∀ i j, ‖z i - z j‖ * ‖F i j‖ ≤ 1) ∧
        (∀ i, HasDerivAt (fun s ↦ q s i) (L (z i) (d i + ∑ j, F i j) - L (z i) a) t) ∧
        ∀ Z, dist Z c ≤ ρ₁ → g t Z = 0 → ∃ i, z i = Z := by
  classical
  set ρ₃ := (ρ₁ + ρ₂) / 2 with hρ₃
  have h13 : ρ₁ < ρ₃ := by linarith
  have h32 : ρ₃ < ρ₂ := by linarith
  have hB : (N : ℝ) / (ρ₃ - ρ₁) = 2 * N / (ρ₂ - ρ₁) := by
    rw [hρ₃, show (ρ₁ + ρ₂) / 2 - ρ₁ = (ρ₂ - ρ₁) / 2 by ring, div_div_eq_mul_div, mul_comm]
  have hφ0 : φ (c + ρ₂) = 0 ∧ L (c + ρ₂) = 0 := hφ.zero _ (by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real]
    exact hρ.le.trans (le_abs_self _))
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound c)
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hφ.deriv z).continuousAt
  -- a circle and a list at every time
  have hrad : ∀ t ∈ Icc t₀ t₁, ∃ R ∈ Ioo ρ₃ ρ₂, ∀ z ∈ sphere c R, g t z ≠ 0 :=
    fun t ht ↦ (hrep t ht).exists_radius h32 le_rfl
  choose! R hRm hRs using hrad
  have hlist (t : ℝ) : ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), t ∈ Icc t₀ t₁ →
      n ≤ N ∧ IsList (g t) (ball c ρ₂) c (R t) p h ∧
        ∀ z, dist z c ≤ ρ₁ → ‖logDeriv h z‖ ≤ b + N / (ρ₃ - ρ₁) := by
    by_cases ht : t ∈ Icc t₀ t₁
    · obtain ⟨n, p, h, hn, hl, hb⟩ := (hrep t ht).list h13 (hRm t ht).1 (hRm t ht).2 (hRs t ht)
      exact ⟨n, p, h, fun _ ↦ ⟨hn, hl, hb⟩⟩
    · exact ⟨0, Fin.elim0, id, fun h ↦ absurd h ht⟩
  choose n p h hl using hlist
  let x : ℝ → Fin N → ℝ := fun t ↦ pad N 0 fun i ↦ φ (p t i)
  -- comparison with a list on another circle
  have hsame {t : ℝ} (ht : t ∈ Icc t₀ t₁) {r : ℝ} (hr : r ∈ Ioo ρ₃ ρ₂) {m : ℕ} {y : Fin m → ℂ}
      {k : ℂ → ℂ} (hm : m ≤ N) (hy : IsList (g t) (ball c ρ₂) c r y k) :
      SameList (x t) (pad N 0 fun i ↦ φ (y i)) :=
    sameList_pad hφ (hl t ht).2.1 hy (h13.trans (hRm t ht).1) (hRm t ht).2 (h13.trans hr.1) hr.2
      (hl t ht).1 hm
  refine ⟨x, {t ∈ Icc t₀ t₁ | ¬Regular g c ρ₃ ρ₂ t},
    finite_irregular hg.joint hI (by linarith) hsub fun t ht ↦ ⟨R t, hRm t ht, hRs t ht⟩,
    ?_, ?_, fun t ht ↦ ⟨R t, n t, p t, h t, (hl t ht).1, h13.trans (hRm t ht).1, (hRm t ht).2,
      (hl t ht).2.1, rfl, fun z hz ↦ hB ▸ (hl t ht).2.2 z hz⟩, ?_⟩
  · -- continuity of the list
    intro ψ hψ t ht
    rw [Metric.continuousWithinAt_iff']
    intro η hη
    have hU : closedBall c (R t) ⊆ ball c ρ₂ := closedBall_subset_ball (hRm t ht).2
    have hR0 : 0 < R t := by linarith [(hRm t ht).1]
    obtain ⟨M', hM'⟩ := hg.joint.sum_near hI isOpen_ball hR0 hU (hsub t ht) (hRs t ht)
      (ψ := fun z ↦ ψ (φ z) - ψ 0) ((hψ.comp hφc).sub continuous_const)
      (show 0 < η / 3 by positivity)
    have hne := hg.joint.eventually_ne hI isOpen_ball hU (hsub t ht) (hRs t ht)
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
  · -- differentiable labels at a regular time
    intro t ht hE
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨r, hr, hrs, hreg⟩ : Regular g c ρ₃ ρ₂ t := by
      by_contra hcon; exact hE ⟨htI, hcon⟩
    have hU : closedBall c r ⊆ ball c ρ₂ := closedBall_subset_ball hr.2
    have hr0 : 0 < r := by linarith [hr.1]
    obtain ⟨m, y, k, hm, hy, hk⟩ := (hrep t htI).list h13 hr.1 hr.2 hrs
    have hyr (i : Fin m) := ball_subset_closedBall (hy.mem i)
    have hy0 (i : Fin m) : g t (y i) = 0 := (hy.zero_iff hU (hyr i)).mpr ⟨i, rfl⟩
    have hmot (i : Fin m) :=
      hg.exists_motion hI isOpen_ball hr0 hU (hsub t htI) hrs hreg (hyr i) (hy0 i)
    choose hD ε β hε hβ0 hβ hβz using hmot
    have hinj := hy.injective isOpen_ball hU (hg.joint.space t (hsub t htI)) hD
    have hratio (i : Fin m) := ratio_eq_sum isOpen_ball hy.diff hy.eq i (hU (hyr i))
      (hy.ne _ (hyr i)) fun j hj h ↦ hj (hinj h)
    -- the branches give the complete list at nearby times
    have hrel : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), Function.Injective (fun i ↦ β i s) ∧
        (∀ i, β i s ∈ closedBall c r) ∧ ∀ i, g s (β i s) = 0 := by
      have hcont (i : Fin m) : ContinuousAt (β i) t := (hβ i).continuousAt
      have e1 : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), ∀ i j, i ≠ j → β i s ≠ β j s := by
        refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h ↦ absurd hij h
        · have : β i t ≠ β j t := by rw [hβ0, hβ0]; exact fun h ↦ hij (hinj h)
          filter_upwards [((hcont i).tendsto.sub (hcont j).tendsto).eventually_ne
            (sub_ne_zero.mpr this)] with s hs _ using sub_ne_zero.mp hs
      have e2 : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), ∀ i, β i s ∈ ball c r :=
        eventually_all.mpr fun i ↦ (hcont i).eventually
          (isOpen_ball.mem_nhds (by rw [hβ0]; exact hy.mem i))
      have e3 : ∀ᶠ s : ℂ in 𝓝 (t : ℂ), ∀ i, g s (β i s) = 0 := by
        refine eventually_all.mpr fun i ↦ ?_
        filter_upwards [hβz i, (hcont i).eventually
          (closedBall_mem_nhds (β i t) (hε i))] with s h1 h2
        rw [hβ0] at h2
        exact (h1 _ h2).mpr rfl
      filter_upwards [e1, e2, e3] with s h1 h2 h3
      exact ⟨fun i j hij ↦ by_contra fun hne ↦ h1 i j hne hij,
        fun i ↦ ball_subset_closedBall (h2 i), h3⟩
    obtain ⟨n', ρ, hρ0, -, -, hlists⟩ :=
      hg.joint.exists_lists hI isOpen_ball hr0 hU (hsub t htI) hrs
    have hn' : n' = m := by
      obtain ⟨y', k', hy'⟩ := hlists t (mem_ball_self hρ0)
      have := hy'.sum_eq hy isOpen_ball hU subset_rfl (fun _ ↦ 1)
        fun i hi ↦ absurd (ball_subset_closedBall (hy'.mem i)) hi
      simpa using this
    subst hn'
    let e : ℂ := c + ρ₂
    let z : Fin N → ℂ := pad N e y
    let F : Fin N → Fin N → ℂ := fun i j ↦
      pad N 0 (fun i' ↦ pad N 0 (fun j' ↦ -(y i' - y j')⁻¹) j) i
    let d : Fin N → ℂ := pad N 0 fun i ↦ if dist (y i) c ≤ ρ₁ then -logDeriv k (y i) else 0
    refine ⟨fun s ↦ pad N 0 fun i ↦ φ (β i s), z, d, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 := (Complex.continuous_ofReal.tendsto t).eventually
        (hrel.and (ball_mem_nhds (t : ℂ) hρ0))
      filter_upwards [e1, Icc_mem_nhds ht.1 ht.2] with s ⟨⟨h1, h2, h3⟩, hsρ⟩ hsI ψ
      obtain ⟨y', k', hy'⟩ := hlists s hsρ
      rw [hsame hsI hr hm hy' ψ, sum_pad hm, sum_pad hm]
      congr 1
      exact hy'.sum_of_zeros hU h1 h2 h3 fun z ↦ ψ (φ z) - ψ 0
    · intro i
      simp only [z, pad]
      split_ifs
      · rw [hβ0]
      · exact hφ0.1.symm
    · intro i
      have hpos : 0 ≤ b + 2 * N / (ρ₂ - ρ₁) := by
        have : 0 < ρ₂ - ρ₁ := by linarith
        positivity
      simp only [d, pad]
      split_ifs with h1 h2
      · rw [norm_neg, ← hB]; exact hk _ h2
      · simpa using hpos
      · simpa using hpos
    · intro i j
      simp only [F, pad]
      split_ifs
      · rw [neg_neg, ← neg_sub, inv_neg, neg_neg]
      all_goals simp
    · intro i j
      simp only [F, z, pad]
      split_ifs
      · rw [norm_neg, norm_inv]; exact mul_inv_le_one
      all_goals simp
    · intro i
      simp only [z, d, F, pad]
      by_cases hi : (i : ℕ) < n'
      · simp only [dif_pos hi]
        set i' : Fin n' := ⟨i, hi⟩
        have h1 := (hφ.deriv (β i' t)).comp_hasDerivAt t (hβ i').comp_ofReal
        rw [hβ0, hratio i'] at h1
        have h2 : ∑ j : Fin N, (if h : (j : ℕ) < n' then -(y i' - y ⟨j, h⟩)⁻¹ else 0)
            = -∑ j, (y i' - y j)⁻¹ := by
          rw [← Finset.sum_neg_distrib]
          exact sum_pad_zero hm fun j ↦ -(y i' - y j)⁻¹
        rw [h2, ← map_sub]
        by_cases h3 : dist (y i') c ≤ ρ₁
        · rw [if_pos h3]
          convert h1 using 2
          ring
        · have h4 := (hφ.zero (y i') (not_le.mp h3).le).2
          rw [h4] at h1 ⊢
          simpa using h1
      · simp only [dif_neg hi]
        have : L e = 0 := hφ0.2
        rw [this]
        simpa using hasDerivAt_const t (0 : ℝ)
    · intro Z hZ hZ0
      obtain ⟨i, hi⟩ := (hy.zero_iff hU (by rw [mem_closedBall]; linarith [hr.1])).mp hZ0
      exact ⟨⟨i, i.2.trans_le hm⟩, by simp [z, pad, hi]⟩

end MMSE.Bounded
