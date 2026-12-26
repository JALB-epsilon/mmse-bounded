import Match.Finite

/-! Reduction to two laws with common indices. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K L : ℝ} {a a' b b' : ℝ → ℝ} {w : ℂ}

lemma imaginary_bound (y : ℝ) : ‖M μ (y*Complex.I)‖ ≤ 1 := by
  rw [← characteristic]
  exact norm_charFun_le_one (μ := μ) (t := y)

/-- A compact law with a zero has zeros of arbitrarily large modulus. -/
theorem far_zero (hμ : IsCompact μ.support) {w₀ : ℂ} (h0 : M μ w₀ = 0) (r : ℝ) :
    ∃ w, r < ‖w‖ ∧ M μ w = 0 := by
  classical
  by_contra! hcon
  have hT := tempered_M hμ
  have hfin : {w | M μ w = 0}.Finite := by
    by_contra hinf
    obtain ⟨x,-,hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall (0:ℂ) r) fun w hw => by
        rw [mem_closedBall_zero_iff]
        by_contra! h
        exact hcon w h hw
    have h1 : ∃ᶠ u in 𝓝[≠] x, u ∈ {w | M μ w = 0} := accPt_iff_frequently_nhdsNE.mp hx
    exact h1 ((hT.eventually_ne x).mono fun u hu hu' => hu hu')
  set Z := hfin.toFinset
  have hZ (u : ℂ) : u ∈ Z ↔ M μ u = 0 := by simp [Z]
  have h00 : (0:ℂ) ∉ Z := by rw [hZ, M_zero]; exact one_ne_zero
  have htw : Twins (M μ) (rootProd Z (ord μ)) := by
    refine ⟨hT,tempered_rootProd _ _,fun u => ?_⟩
    by_cases hu : u ∈ Z
    · rw [rootProd_order _ h00 hu, order_ord hμ]
    · rw [((tempered_rootProd Z (ord μ)).an u).analyticOrderAt_eq_zero.mpr (rootProd_ne _ h00 hu),
        (M_entire hμ u).analyticOrderAt_eq_zero]
      exact fun h => hu ((hZ u).mpr h)
  obtain ⟨c,hc⟩ := htw.exp_factor
  obtain ⟨R,hR⟩ : ∃ R : ℝ, ∀ u ∈ Z, ‖u‖ ≤ R := by
    obtain ⟨R,hR⟩ := (Z.image fun u => ‖u‖).finite_toSet.bddAbove
    exact ⟨R,fun u hu => hR (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))⟩
  have hw0 : w₀ ∈ Z := (hZ w₀).mpr h0
  have hR0 : 0 < R := (norm_pos_iff.mpr fun h => h00 (h ▸ hw0)).trans_le (hR w₀ hw0)
  -- the polynomial is large far away
  have hbig (z : ℂ) (hz : ‖z‖ = 3*R) : 2 ≤ ‖rootProd Z (ord μ) z‖ := by
    have h1 (u : ℂ) (hu : u ∈ Z) : 2 ≤ ‖1-z/u‖ := by
      have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr fun h => h00 (h ▸ hu)
      have h2 : 3 ≤ ‖z/u‖ := by
        rw [norm_div, hz, le_div_iff₀ hu0]
        have := hR u hu
        linarith
      have h3 := norm_sub_norm_le (z/u) 1
      rw [norm_one, norm_sub_rev] at h3
      linarith
    have h2 : 1 ≤ ord μ w₀ := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      have h3 := order_ord hμ w₀
      rw [h] at h3
      exact ((M_entire hμ w₀).analyticOrderAt_eq_zero.mp h3) h0
    rw [rootProd, norm_prod, ← Finset.mul_prod_erase Z _ hw0]
    have h3 : 2 ≤ ‖(1-z/w₀)^(ord μ w₀)‖ := by
      rw [norm_pow]
      calc (2:ℝ) = 2^1 := (pow_one 2).symm
        _ ≤ ‖1-z/w₀‖^1 := by gcongr; exact h1 w₀ hw0
        _ ≤ _ := pow_le_pow_right₀ (by linarith [h1 w₀ hw0]) h2
    have h4 : 1 ≤ ∏ u ∈ Z.erase w₀, ‖(1-z/u)^(ord μ u)‖ := by
      refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun x y hx hy =>
        one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun u hu => ?_
      rw [norm_pow]
      exact one_le_pow₀ (by linarith [h1 u (Finset.mem_of_mem_erase hu)])
    nlinarith
  have hn (s : ℝ) (hs : |s| = 1) : ‖((s*(3*R) : ℝ):ℂ)*Complex.I‖ = 3*R := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs,
      one_mul, abs_of_pos (by linarith)]
  have e1 := imaginary_bound (μ := μ) (1*(3*R))
  have e2 := imaginary_bound (μ := μ) (-1*(3*R))
  have b1 := hbig _ (hn 1 abs_one)
  have b2 := hbig _ (hn (-1) (by rw [abs_neg, abs_one]))
  rw [hc, norm_mul] at e1 e2
  have h5 : ‖Complex.exp (c*(((1*(3*R) : ℝ):ℂ)*Complex.I))‖ *
      ‖Complex.exp (c*(((-1*(3*R) : ℝ):ℂ)*Complex.I))‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add]
    have : c*(((1*(3*R) : ℝ):ℂ)*Complex.I) + c*(((-1*(3*R) : ℝ):ℂ)*Complex.I) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, norm_one]
  have p1 : 0 < ‖Complex.exp (c*(((1*(3*R) : ℝ):ℂ)*Complex.I))‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have p2 : 0 < ‖Complex.exp (c*(((-1*(3*R) : ℝ):ℂ)*Complex.I))‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  generalize ‖Complex.exp (c*(((1*(3*R) : ℝ):ℂ)*Complex.I))‖ = A at *
  generalize ‖Complex.exp (c*(((-1*(3*R) : ℝ):ℂ)*Complex.I))‖ = B at *
  have q1 : A*2 ≤ 1 := (mul_le_mul_of_nonneg_left b1 p1.le).trans e1
  have q2 : B*2 ≤ 1 := (mul_le_mul_of_nonneg_left b2 p2.le).trans e2
  nlinarith

/-- All counts agree. -/
structure Counted (μ ν : Measure ℝ) : Prop where
  left : IsCompact μ.support
  right : IsCompact ν.support
  eq : ∀ w c, w ≠ 0 → count μ w c = count ν w c

namespace Counted
variable (h : Counted μ ν)
include h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma sum (hw : w ≠ 0) : ord μ w + ord (mirror μ) w = ord ν w + ord (mirror ν) w := by
  classical
  set S := (zeros (ord μ w) ∪ zeros (ord (mirror μ) w)) ∪
    (zeros (ord ν w) ∪ zeros (ord (mirror ν) w))
  rw [← count_sum (S := S) w (fun x hx => by simp [S, hx]) (fun x hx => by simp [S, hx]),
    ← count_sum (S := S) w (fun x hx => by simp [S, hx]) (fun x hx => by simp [S, hx])]
  exact Finset.sum_congr rfl fun c _ => h.eq w c hw

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma balanced (hw : w ≠ 0) (hb : ord μ w = ord (mirror μ) w) : ord ν w = ord (mirror ν) w := by
  by_contra hne
  obtain ⟨c,hc⟩ := exists_single hne
  rw [← h.eq w c hw] at hc
  exact single_ne hc hb

/-- Finitely many unbalanced zeros. -/
theorem finite {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hag : Agreement μ ν l)
    (hfin : {w | w ≠ 0 ∧ ord μ w ≠ ord (mirror μ) w}.Finite) {w₀ : ℂ} (hz : M μ w₀ = 0) :
    Matching μ ν ∨ Matching μ (mirror ν) := by
  classical
  have hμm := mirror_compact h.left
  have hνm := mirror_compact h.right
  set U := hfin.toFinset
  have hU (u : ℂ) : u ∈ U ↔ u ≠ 0 ∧ ord μ u ≠ ord (mirror μ) u := by simp [U]
  have h0 : (0:ℂ) ∉ U := by rw [hU]; exact fun h => h.1 rfl
  have hbal {w : ℂ} (hw : w ≠ 0) (hwU : w ∉ U) : ord μ w = ord (mirror μ) w ∧
      ord ν w = ord μ w ∧ ord (mirror ν) w = ord μ w := by
    have h1 : ord μ w = ord (mirror μ) w := by
      by_contra hne
      exact hwU ((hU w).mpr ⟨hw,hne⟩)
    have h2 := h.balanced hw h1
    have h3 := h.sum hw
    omega
  -- the two sums of orders
  have hneg (κ : Measure ℝ) : ∑ u ∈ U, ord (mirror κ) u = ∑ u ∈ U, ord κ u := by
    have hU' (u : ℂ) (hu : u ∈ U) : -u ∈ U := by
      rw [hU] at hu ⊢
      refine ⟨neg_ne_zero.mpr hu.1,?_⟩
      rw [ord_mirror, neg_neg, ← ord_mirror]
      exact hu.2.symm
    exact Finset.sum_nbij' (fun u => -u) (fun u => -u) hU' hU' (fun u _ => neg_neg u)
      (fun u _ => neg_neg u) fun u _ => ord_mirror u
  have hsum : ∑ u ∈ U, ord μ u = ∑ u ∈ U, ord ν u := by
    have h1 : ∑ u ∈ U, (ord μ u + ord (mirror μ) u) = ∑ u ∈ U, (ord ν u + ord (mirror ν) u) :=
      Finset.sum_congr rfl fun u hu => h.sum ((hU u).mp hu).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hneg μ, hneg ν] at h1
    omega
  -- the product of the two transforms
  have htw : Twins (M (pair μ)) (M (pair ν)) := by
    have hc {κ : Measure ℝ} [IsProbabilityMeasure κ] (hκ : IsCompact κ.support) :
        Tempered (M (pair κ)) := by
      rw [show M (pair κ) = fun z => M κ z * M (mirror κ) z from funext fun z => pair_M z]
      exact (tempered_M hκ).mul (tempered_M (mirror_compact hκ))
    refine ⟨hc h.left,hc h.right,fun w => ?_⟩
    rw [pair_order h.left, pair_order h.right]
    by_cases hw : w = 0
    · rw [hw, ord_zero, ord_zero, ord_zero, ord_zero]
    · rw [h.sum hw]
  obtain ⟨c,hc⟩ := htw.exp_factor
  obtain ⟨R,hR⟩ : ∃ R : ℝ, ∀ u ∈ U, ‖u‖ ≤ R := by
    obtain ⟨R,hR⟩ := (U.image fun u => ‖u‖).finite_toSet.bddAbove
    exact ⟨R,fun u hu => hR (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))⟩
  let Far (κ : Measure ℝ) (r : ℝ) : Prop := ∃ (w : ℂ) (m : ℕ) (g₁ g₂ : ℂ → ℂ), r < ‖w‖ ∧
    w ∉ U ∧ Local μ w m g₁ ∧ Local κ w m g₂ ∧ lead g₁ w = lead g₂ w
  have key (r : ℝ) : Far ν r ∨ Far (mirror ν) r := by
    obtain ⟨w,hw,hw0⟩ := far_zero h.left hz (max r (max R 0))
    have hwr : r < ‖w‖ := (le_max_left _ _).trans_lt hw
    have hwU : w ∉ U := fun hu => absurd (hR w hu)
      (not_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hw))
    have hwne : w ≠ 0 := norm_pos_iff.mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hw)
    obtain ⟨e1,e2,e3⟩ := hbal hwne hwU
    obtain ⟨m,hm⟩ : ∃ m, ord μ w = m+1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h1 => ?_
      have h3 := order_ord h.left w
      rw [h1] at h3
      exact ((M_entire h.left w).analyticOrderAt_eq_zero.mp h3) hw0
    obtain ⟨g₁,h₁⟩ := exists_local h.left hm
    obtain ⟨g₂,h₂⟩ := exists_local hμm (e1.symm.trans hm)
    obtain ⟨g₃,h₃⟩ := exists_local h.right (e2.trans hm)
    obtain ⟨g₄,h₄⟩ := exists_local hνm (e3.trans hm)
    have hadd := balanced_eq hl hag hwne h₁ h₂ h₃ h₄
    have hmul : lead g₁ w * lead g₂ w = lead g₃ w * lead g₄ w := by
      have h5 {κ κ' : Measure ℝ} {f f' : ℂ → ℂ} (hf : Local κ w m f) (hf' : Local κ' w m f') :
          ∀ᶠ z in 𝓝 w, M κ z * M κ' z = (z-w)^(2*(m+1)) * (f z * f' z) := by
        filter_upwards [hf.eq,hf'.eq] with z hz hz'
        rw [hz,hz',two_mul,pow_add]
        ring
      have h6 := cancel_local (A := fun _ => 1) (B := fun _ => 1) continuousAt_const
        continuousAt_const (h₁.an.fun_mul h₂.an).continuousAt (h₃.an.fun_mul h₄.an).continuousAt
        (h5 h₁ h₂) (h5 h₃ h₄) (c := c) fun z => by
          rw [mul_one, mul_one, ← pair_M, ← pair_M, hc z]
      simp only [mul_one] at h6
      have h7 := lead_congr h6
      rw [lead_mul h₁.an.differentiableAt h₂.an.differentiableAt h₁.ne h₂.ne,
        lead_mul (g := fun z => Complex.exp (c*z)) (by fun_prop)
          (h₃.an.differentiableAt.fun_mul h₄.an.differentiableAt) (Complex.exp_ne_zero _)
          (mul_ne_zero h₃.ne h₄.ne), lead_exp, one_mul,
        lead_mul h₃.an.differentiableAt h₄.an.differentiableAt h₃.ne h₄.ne] at h7
      exact h7
    have h8 : (lead g₁ w - lead g₃ w) * (lead g₁ w - lead g₄ w) = 0 := by
      linear_combination lead g₁ w * hadd - hmul
    rcases mul_eq_zero.mp h8 with h9 | h9
    · exact Or.inl ⟨w,m,g₁,g₃,hwr,hwU,h₁,h₃,sub_eq_zero.mp h9⟩
    · exact Or.inr ⟨w,m,g₁,g₄,hwr,hwU,h₁,h₄,sub_eq_zero.mp h9⟩
  have hoff (w : ℂ) (hw : w ∉ U) : ord μ w = ord ν w ∧ ord μ w = ord (mirror ν) w := by
    by_cases hw0 : w = 0
    · rw [hw0, ord_zero, ord_zero, ord_zero]
      exact ⟨rfl,rfl⟩
    · obtain ⟨-,e2,e3⟩ := hbal hw0 hw
      exact ⟨e2.symm,e3.symm⟩
  by_cases hall : ∀ r, Far ν r
  · exact Or.inl (matching_of_lead h.left h.right h0 (fun w hw => (hoff w hw).1) hsum hall)
  · refine Or.inr (matching_of_lead h.left hνm h0 (fun w hw => (hoff w hw).2)
      (hsum.trans (hneg ν).symm) fun r => ?_)
    push_neg at hall
    obtain ⟨r₁,hr₁⟩ := hall
    have mono {κ : Measure ℝ} {r r' : ℝ} (hr : r ≤ r') (hF : Far κ r') : Far κ r := by
      obtain ⟨w,m,g₁,g₂,h1,h2⟩ := hF
      exact ⟨w,m,g₁,g₂,hr.trans_lt h1,h2⟩
    exact mono (le_max_left r r₁) ((key (max r r₁)).resolve_left
      fun h9 => hr₁ (mono (le_max_right _ _) h9))

/-- Infinitely many unbalanced zeros give equations between single weights in fixed
orientations. -/
theorem infinite {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hag : Agreement μ ν l)
    (hinf : {w | w ≠ 0 ∧ ord μ w ≠ ord (mirror μ) w}.Infinite) :
    ∃ (σ τ : Bool) (V : Set ℂ) (c : ℂ → ℂ), V.Infinite ∧ Single (side μ σ) (side ν τ) V c := by
  classical
  let V : Bool × Bool → Set ℂ := fun s => {w | w ≠ 0 ∧ ∃ c, Present μ w c s.1 ∧
    Present ν w c s.2 ∧ count μ w c = 1 ∧ count ν w c = 1}
  obtain ⟨s,hs⟩ : ∃ s, (V s).Infinite := by
    by_contra! hcon
    refine hinf ((Set.finite_iUnion hcon).subset fun w hw => ?_)
    obtain ⟨c,hc⟩ := exists_single hw.2
    have hc' := (h.eq w c hw.1).symm.trans hc
    obtain ⟨σ,-⟩ := Fintype.card_eq_one_iff.mp hc
    obtain ⟨τ,-⟩ := Fintype.card_eq_one_iff.mp hc'
    exact mem_iUnion.mpr ⟨(σ,τ),hw.1,c,σ.2,τ.2,hc,hc'⟩
  have hs' (w : ℂ) (hw : w ∈ V s) := hw.2
  choose! c hc using hs'
  refine ⟨s.1,s.2,V s,c,hs,side_compact h.left _,side_compact h.right _,fun w hw => hw.1,
    fun w hw => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hc w hw
  refine ⟨_,_,leaf h.left w s.1,leaf h.right w s.2,h1,h2,?_⟩
  have key {κ : Measure ℝ} [IsProbabilityMeasure κ] (hκ : IsCompact κ.support) {σ : Bool}
      (hp : Present κ w (c w) σ) (hcard : count κ w (c w) = 1) (t : ℂ) :
      ∑ σ : {σ // Present κ w (c w) σ}, sg σ * term κ (t^2) (germ hκ w (c w) σ t) =
        term (side κ σ) (t^2) ((leaf hκ w σ).point t (c w)) := by
    obtain ⟨σ',hσ⟩ := Fintype.card_eq_one_iff.mp hcard
    rw [Fintype.sum_eq_single (⟨σ,hp⟩ : {σ // Present κ w (c w) σ})
      fun τ hτ => absurd ((hσ τ).trans (hσ _).symm) hτ, side_term, germ]
  filter_upwards [single_root (leaf h.left w true) (leaf h.left w false) (leaf h.right w true)
    (leaf h.right w false) hw.1 hl hag (c w)] with t ht
  have h9 := (part_sum h.left w (c w) t).symm.trans (ht.trans (part_sum h.right w (c w) t))
  rwa [key h.left h1 h3, key h.right h2 h4] at h9

end Counted

end MMSE.Symm
