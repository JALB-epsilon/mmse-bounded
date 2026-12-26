import Bounded.Heat

/-! Sums over the zeros inside a circle depend continuously on time. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {G h k : ℂ → ℂ} {g : ℂ → ℂ → ℂ} {I U : Set ℂ} {a c t₀ : ℂ} {R ε : ℝ} {n m : ℕ}
  {p : Fin n → ℂ} {q : Fin m → ℂ}

/-- The multiplicity in a list is the order of the zero. -/
theorem IsList.order_eq (hl : IsList G U c R p h) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    analyticOrderAt G z = ((Finset.univ.filter fun i ↦ p i = z).card : ℕ∞) := by
  classical
  have hzU := hUo.mem_nhds (hU hz)
  let u : ℂ → ℂ := fun w ↦ (∏ i ∈ Finset.univ.filter fun i ↦ ¬p i = z, (w - p i)) * h w
  have hh : AnalyticAt ℂ h z := hl.diff.analyticAt hzU
  have hu : AnalyticAt ℂ u z :=
    (Finset.analyticAt_fun_prod _ fun i _ ↦ analyticAt_id.sub analyticAt_const).mul hh
  have hu0 : u z ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦
    sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)) (hl.ne z hz)
  have heq : ∀ᶠ w in 𝓝 z, G w = (w - z) ^ (Finset.univ.filter fun i ↦ p i = z).card • u w := by
    filter_upwards [hzU] with w hw
    rw [hl.eq w hw, ← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i ↦ p i = z,
      Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.prod_const, smul_eq_mul, mul_assoc]
  have hG : AnalyticAt ℂ G z := (((analyticAt_id.sub analyticAt_const).pow _).smul hu).congr
    (heq.mono fun _ h ↦ h.symm)
  exact hG.analyticOrderAt_eq_natCast.mpr ⟨u, hu, hu0, heq⟩

/-- Sums over the zeros in a smaller disc. -/
theorem IsList.sum_eq (hl : IsList G U c R p h) (hl' : IsList G U a ε q k) (hUo : IsOpen U)
    (hU : closedBall c R ⊆ U) (hsub : closedBall a ε ⊆ closedBall c R) (ψ : ℂ → ℝ)
    (h0 : ∀ i, p i ∉ closedBall a ε → ψ (p i) = 0) : ∑ i, ψ (p i) = ∑ j, ψ (q j) := by
  classical
  have hUa := hsub.trans hU
  rw [Finset.sum_comp ψ p, Finset.sum_comp ψ q]
  symm
  have hss : Finset.univ.image q ⊆ Finset.univ.image p := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    have hj := ball_subset_closedBall (hl'.mem j)
    obtain ⟨i, hi⟩ := (hl.zero_iff hU (hsub hj)).mp ((hl'.zero_iff hUa hj).mpr ⟨j, rfl⟩)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  refine (Finset.sum_congr rfl fun z hz ↦ ?_).trans (Finset.sum_subset hss fun z hz hz' ↦ ?_)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    have hj := ball_subset_closedBall (hl'.mem j)
    have h1 := (hl'.order_eq hUo hUa hj).symm.trans (hl.order_eq hUo hU (hsub hj))
    rw [ENat.coe_inj.mp h1]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    rw [h0 i fun hi ↦ hz' ?_, smul_zero]
    obtain ⟨j, hj⟩ := (hl'.zero_iff hUa hi).mp ((hl.zero_iff hU (hsub hi)).mpr ⟨i, rfl⟩)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩

/-- Small separated discs about finitely many points. -/
theorem exists_separated (T : Finset ℂ) (hT : ∀ a ∈ T, a ∈ ball c R) {P : ℂ → ℝ → Prop}
    (hP : ∀ a ∈ T, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P a ε) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a ∈ T, closedBall a ε ⊆ ball c R) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ε < dist a b) ∧ ∀ a ∈ T, P a ε := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ T, closedBall a ε ⊆ ball c R :=
    (Finset.eventually_all T).mpr fun a ha ↦ by
      obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds (hT a ha))
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact (closedBall_subset_closedBall hε.2.le).trans hδs
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ε < dist a b :=
    (Finset.eventually_all T).mpr fun a _ ↦ (Finset.eventually_all T).mpr fun b _ ↦ by
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h ↦ absurd hab h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr hab))] with ε hε _
        linarith [hε.2]
  obtain ⟨ε, h3, h4, h5, h6⟩ :=
    (h1.and (h2.and (((Finset.eventually_all T).mpr hP).and self_mem_nhdsWithin))).exists
  exact ⟨ε, h6, h3, h4, h5⟩

/-- Sums of a continuous function over the zeros are continuous in time. -/
theorem Joint.sum_near (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U) (hR : 0 < R)
    (hU : closedBall c R ⊆ U) (ht₀ : t₀ ∈ I) (hs : ∀ z ∈ sphere c R, g t₀ z ≠ 0)
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), IsList (g t) U c R p h →
      |∑ i, ψ (p i) - M| ≤ η := by
  classical
  obtain ⟨N, ρ, hρ, -, -, hlist⟩ := hg.exists_lists hI hUo hR hU ht₀ hs
  obtain ⟨p₀, h₀, hl₀⟩ := hlist t₀ (mem_ball_self hρ)
  set T := Finset.univ.image p₀ with hT
  have hTz (a : ℂ) (ha : a ∈ T) : a ∈ ball c R ∧ g t₀ a = 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨hl₀.mem i,
      (hl₀.zero_iff hU (ball_subset_closedBall (hl₀.mem i))).mpr ⟨i, rfl⟩⟩
  have hzT {a : ℂ} (ha : a ∈ closedBall c R) (h0 : g t₀ a = 0) : a ∈ T := by
    obtain ⟨i, rfl⟩ := (hl₀.zero_iff hU ha).mp h0
    exact Finset.mem_image_of_mem p₀ (Finset.mem_univ i)
  set η' := η / (N + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨ε, hε, hεR, hεs, hεψ⟩ := exists_separated (c := c) (R := R)
    (P := fun a ε ↦ ∀ z ∈ closedBall a ε, |ψ z - ψ a| ≤ η') T (fun a ha ↦ (hTz a ha).1)
    fun a _ ↦ by
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hψ.continuousAt η' hη'0
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z hz
      exact (hδs (lt_of_le_of_lt hz hε.2)).le
  have hεc {a : ℂ} (ha : a ∈ T) : closedBall a ε ⊆ closedBall c R :=
    (hεR a ha).trans ball_subset_closedBall
  have hεne {a : ℂ} (ha : a ∈ T) : ∀ z ∈ sphere a ε, g t₀ z ≠ 0 := by
    intro z hz h0
    have hza : dist z a = ε := hz
    have hzT' := hzT (hεc ha (sphere_subset_closedBall hz)) h0
    by_cases hzz : z = a
    · rw [hzz, dist_self] at hza; linarith
    · linarith [hεs z hzT' a ha hzz]
  have hloc (a : ℂ) (ha : a ∈ T) :=
    hg.exists_lists hI hUo hε ((hεc ha).trans hU) ht₀ (hεne ha)
  choose! nn r hr hrI hrd hrl using hloc
  -- membership in the small discs
  let χ : ℂ → ℂ → ℝ := fun a z ↦ if z ∈ closedBall a ε then 1 else 0
  have hχle (z : ℂ) : ∑ a ∈ T, χ a z ≤ 1 := by
    by_cases hz : ∃ a ∈ T, z ∈ closedBall a ε
    · obtain ⟨a, ha, hza⟩ := hz
      rw [Finset.sum_eq_single a (fun b hb hba ↦ if_neg fun hzb ↦ ?_) fun h ↦ absurd ha h]
      · exact (if_pos hza).le
      · have h1 := dist_triangle_left a b z
        have h2 : dist z a ≤ ε := hza
        have h3 : dist z b ≤ ε := hzb
        linarith [hεs a ha b hb (Ne.symm hba)]
    · push_neg at hz
      rw [Finset.sum_eq_zero fun a ha ↦ if_neg (hz a ha)]
      exact zero_le_one
  have hcount {t : ℂ} {n : ℕ} {p : Fin n → ℂ} {h : ℂ → ℂ} (hl : IsList (g t) U c R p h)
      (ht : ∀ a ∈ T, t ∈ ball t₀ (r a)) (θ : ℂ → ℝ) {a : ℂ} (ha : a ∈ T) :
      ∃ q : Fin (nn a) → ℂ, (∀ j, q j ∈ closedBall a ε) ∧
        ∑ i, χ a (p i) * θ (p i) = ∑ j, θ (q j) := by
    obtain ⟨q, k, hq⟩ := hrl a ha t (ht a ha)
    have hqa (j) := ball_subset_closedBall (hq.mem j)
    refine ⟨q, hqa, (hl.sum_eq hq hUo hU (hεc ha) (fun z ↦ χ a z * θ z) fun i hi ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
    · simp only [χ, if_neg hi, zero_mul]
    · simp only [χ, if_pos (hqa j), one_mul]
  have hcard {t : ℂ} {n : ℕ} {p : Fin n → ℂ} {h : ℂ → ℂ} (hl : IsList (g t) U c R p h)
      (ht : ∀ a ∈ T, t ∈ ball t₀ (r a)) :
      ∑ i, ∑ a ∈ T, χ a (p i) = ∑ a ∈ T, (nn a : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨q, -, h1⟩ := hcount hl ht (fun _ ↦ 1) ha
    simpa using h1
  have hrt₀ : ∀ a ∈ T, t₀ ∈ ball t₀ (r a) := fun a ha ↦ mem_ball_self (hr a ha)
  have hN : ∑ a ∈ T, (nn a : ℝ) = N := by
    rw [← hcard hl₀ hrt₀]
    have h1 (i : Fin N) : ∑ a ∈ T, χ a (p₀ i) = 1 := by
      refine le_antisymm (hχle _) ?_
      have h2 : p₀ i ∈ T := Finset.mem_image_of_mem p₀ (Finset.mem_univ i)
      refine le_trans (b := χ (p₀ i) (p₀ i)) (if_pos (mem_closedBall_self hε.le)).ge ?_
      exact Finset.single_le_sum (f := fun a ↦ χ a (p₀ i))
        (fun a _ ↦ by simp only [χ]; split_ifs <;> norm_num) h2
    simp [h1]
  refine ⟨∑ a ∈ T, nn a * ψ a, ?_⟩
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ T, t ∈ ball t₀ (r a) :=
    (Finset.eventually_all T).mpr fun a ha ↦ ball_mem_nhds t₀ (hr a ha)
  filter_upwards [hev, ball_mem_nhds t₀ hρ] with t ht htρ n p h hl
  -- every zero is in one of the small discs
  have hnN : (n : ℝ) = N := by
    obtain ⟨p', h', hl'⟩ := hlist t htρ
    have := hl.sum_eq hl' hUo hU subset_rfl (fun _ ↦ 1)
      fun i hi ↦ absurd (ball_subset_closedBall (hl.mem i)) hi
    simpa using this
  have hall (i : Fin n) : ∑ a ∈ T, χ a (p i) = 1 := by
    have h1 : ∑ i, ∑ a ∈ T, χ a (p i) = ∑ _i : Fin n, (1 : ℝ) := by
      rw [hcard hl ht, hN]; simp [hnN]
    exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hχle (p i)).mp h1 i (Finset.mem_univ i)
  have hsum : ∑ i, ψ (p i) = ∑ a ∈ T, ∑ i, χ a (p i) * ψ (p i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hall, one_mul]
  rw [hsum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a ∈ T, |∑ i, χ a (p i) * ψ (p i) - nn a * ψ a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ T, nn a * η' := Finset.sum_le_sum fun a ha ↦ by
        obtain ⟨q, hq, h1⟩ := hcount hl ht ψ ha
        have h2 : (nn a : ℝ) * ψ a = ∑ _j : Fin (nn a), ψ a := by simp
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ hεψ a ha (q j) (hq j)).trans (le_of_eq ?_))
        simp
    _ = N * η' := by rw [← Finset.sum_mul, hN]
    _ ≤ η := by
        rw [hη', ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

end MMSE.Bounded
