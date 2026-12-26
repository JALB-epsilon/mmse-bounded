import Match.Cases

/-! Infinitely many equations between single weights give common indices. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
  {K : ℝ} {a a' b b' : ℝ → ℝ} {x : ℕ → ℝ} {V : Set ℂ} {c : ℂ → ℂ}

/-- Equations between single weights of two laws at the points of a set. -/
structure Single (P R : Measure ℝ) (V : Set ℂ) (c : ℂ → ℂ) : Prop where
  left : IsCompact P.support
  right : IsCompact R.support
  ne : ∀ w ∈ V, w ≠ 0
  eq : ∀ w ∈ V, ∃ (m n : ℕ) (f : Branches P w m) (g : Branches R w n), c w ∈ zeros m ∧
    c w ∈ zeros n ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), term P (t^2) (f.point t (c w)) =
      term R (t^2) (g.point t (c w))

/-- A match with a common index: equal weights and equal critical values. -/
structure Common (P R : Measure ℝ) (a b : ℝ → ℝ) (j l : ℤ) (z y : ℝ → ℂ) (C T₁ : ℝ) : Prop where
  left : Follows P a z j C T₁
  right : Follows R b y l C T₁
  cont_left : ContinuousOn z (Ici T₁)
  cont_right : ContinuousOn y (Ici T₁)
  weight : ∀ T, T₁ ≤ T → weight P T (z T) = weight R T (y T)
  peak : ∀ T, T₁ ≤ T → peak P T (z T) = peak R T (y T)

lemma follows_mono {μ : Measure ℝ} {z : ℝ → ℂ} {j : ℤ} {C C' T₁ T₂ : ℝ}
    (h : Follows μ a z j C T₁) (h0 : ∀ T, 0 ≤ spread (posHalf μ) (negHalf μ) a T) (hC : C ≤ C')
    (hT : T₁ ≤ T₂) : Follows μ a z j C' T₂ := by
  refine ⟨fun T h1 => h.zero T (hT.trans h1), fun T h1 => ?_, fun T h1 => ?_⟩
  · exact (h.near T (hT.trans h1)).trans (mul_le_mul_of_nonneg_right hC (h0 T))
  · obtain ⟨e,he,hw⟩ := h.weight T (hT.trans h1)
    exact ⟨e,he.trans (mul_le_mul_of_nonneg_right hC (h0 T)),hw⟩

lemma branch_facts {w a : ℂ} {m : ℕ} (f : Branches P w m)
    (ha : a ∈ zeros m) : AnalyticAt ℂ (fun t => f.point t a) 0 ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), moment P 0 (t^2) (f.point t a) = 0) ∧
        Tendsto (fun t => f.point t a) (𝓝 0) (𝓝 w) := by
  have h1 : AnalyticAt ℂ (fun t => f.point t a) 0 := by
    unfold Branches.point
    exact analyticAt_const.add (analyticAt_id.mul (f.analytic ha))
  refine ⟨h1,(f.root a ha).filter_mono nhdsWithin_le_nhds,?_⟩
  have h2 := h1.continuousAt.tendsto
  have h3 : f.point 0 a = w := by simp [Branches.point]
  rwa [h3] at h2

/-- Any finite number of the equations at late times. -/
theorem Single.family (h : Single P R V c) (hP : Framed P K a a') (hR : Framed R K b b')
    (S : Finset ℂ) (hS : ∀ w ∈ S, w ∈ V) :
    ∃ (j l : {w // w ∈ S} → ℤ) (z y : {w // w ∈ S} → ℝ → ℂ) (C T₁ : {w // w ∈ S} → ℝ),
      Function.Injective j ∧ ∀ s, Common P R a b (j s) (l s) (z s) (y s) (C s) (T₁ s) := by
  classical
  choose! m n f g h1 h2 h3 using h.eq
  let ρ : {w // w ∈ S} ⊕ {w // w ∈ S} → Measure ℝ := Sum.elim (fun _ => P) fun _ => R
  have hρ (i) : IsProbabilityMeasure (ρ i) := by
    rcases i with i | i <;> (simp only [ρ, Sum.elim_inl, Sum.elim_inr]; infer_instance)
  let δ : {w // w ∈ S} → {w // w ∈ S} ⊕ {w // w ∈ S} → ℂ := fun s =>
    Sum.elim (fun i => if s = i then 1 else 0) fun i => if s = i then -1 else 0
  have fP (s : {w // w ∈ S}) := branch_facts (f s (hS s s.2)) (h1 s (hS s s.2))
  have fR (s : {w // w ∈ S}) := branch_facts (g s (hS s s.2)) (h2 s (hS s s.2))
  obtain ⟨t₀,Z,h0,e1,e2,e3,e4⟩ := late (κ := {w // w ∈ S} ⊕ {w // w ∈ S}) (ρ := ρ)
    (z := Sum.elim (fun s t => (f s (hS s s.2)).point t (c s))
      fun s t => (g s (hS s s.2)).point t (c s))
    (A := Sum.elim δ fun _ _ => 0) (E := Sum.elim (fun _ _ => 0) δ)
    (fun i => by rcases i with i | i; exacts [h.left, h.right])
    (fun i => by rcases i with i | i; exacts [(fP i).1, (fR i).1])
    (fun i => by rcases i with i | i; exacts [(fP i).2.1, (fR i).2.1])
    (fun k => by
      rcases k with s | s
      · filter_upwards [h3 s (hS s s.2)] with t ht
        simp only [Sum.elim_inl, zero_mul, add_zero, Fintype.sum_sum_type, δ, Sum.elim_inr, ρ,
          ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [ht, add_neg_cancel]
      · have h4 := crit_match h.left h.right (h.ne s (hS s s.2))
          ((f s (hS s s.2)).analytic (h1 s (hS s s.2)))
          ((g s (hS s s.2)).analytic (h2 s (hS s s.2))) (fP s).2.1 (fR s).2.1 (h3 s (hS s s.2))
        filter_upwards [h4] with t ht
        simp only [Sum.elim_inl, zero_mul, zero_add, Fintype.sum_sum_type, δ, Sum.elim_inr, ρ,
          ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        unfold Branches.point
        rw [ht, add_neg_cancel])
  choose j C T₁ hj using fun s => hP.follows (Z (Sum.inl s)) t₀ (e1 _) (e2 (Sum.inl s))
  choose l C' T₂ hl using fun s => hR.follows (Z (Sum.inr s)) t₀ (e1 _) (e2 (Sum.inr s))
  have := hP.zero_right; have := hP.zero_left; have := hR.zero_right; have := hR.zero_left
  have n1 := hP.balance.spread_nonneg
  have n2 := hR.balance.spread_nonneg
  refine ⟨j, l, fun s => Z (Sum.inl s), fun s => Z (Sum.inr s), fun s => max (C s) (C' s),
    fun s => max (t₀+1) (max (T₁ s) (T₂ s)), fun s s' hss => ?_, fun s => ?_⟩
  · by_contra hne
    refine hP.index_ne (t₀ := t₀) (hj s) (hj s') (e4 (Sum.inl s) (Sum.inl s') rfl ?_) hss
    have h5 : (s:ℂ) ≠ s' := fun h6 => hne (Subtype.ext h6)
    exact (((fP s).2.2.prodMk_nhds (fP s').2.2).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h5)).filter_mono nhdsWithin_le_nhds
  · have m1 : t₀ < max (t₀+1) (max (T₁ s) (T₂ s)) :=
      (lt_add_one t₀).trans_le (le_max_left _ _)
    refine ⟨follows_mono (hj s) n1 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)),
      follows_mono (hl s) n2 (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _)),
      (e1 _).mono (Ici_subset_Ici.mpr m1.le), (e1 _).mono (Ici_subset_Ici.mpr m1.le),
      fun T hT => ?_, fun T hT => ?_⟩
    · have h5 := e3 (Sum.inl s) T (m1.trans_le hT)
      simp only [Sum.elim_inl, zero_mul, add_zero, Fintype.sum_sum_type, δ, Sum.elim_inr, ρ,
        ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h5
      exact add_neg_eq_zero.mp h5
    · have h5 := e3 (Sum.inr s) T (m1.trans_le hT)
      simp only [Sum.elim_inl, zero_mul, zero_add, Fintype.sum_sum_type, δ, Sum.elim_inr, ρ,
        ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h5
      exact add_neg_eq_zero.mp h5

/-- The first correction to the ratio of the sizes determines the difference of the squares. -/
theorem Common.ratio {j l : ℤ} {z y : ℝ → ℂ} {C T₁ : ℝ} (h : Common P R a b j l z y C T₁)
    (hP : Framed P K a a') (hR : Framed R K b b') (hx : Times P a x) (hy : Times R b x) :
    Tendsto (fun n => x n * (size P a (x n) / size R b (x n) - 1)) atTop
      (𝓝 (-(height l^2/(2*K^2)) + height j^2/(2*K^2))) ∧
      ((-1:ℂ)^j = (-1)^l) := by
  have := hP.zero_right; have := hP.zero_left; have := hR.zero_right; have := hR.zero_left
  have h1 := h.left.tendsto_norm_scaled hP.balance hx.top hx.small
  have h2 := h.right.tendsto_norm_scaled hR.balance hy.top hy.small
  have h3 := (h.left.tendsto_scaled hP.balance hx.top hx.small)
  have h4 := (h.right.tendsto_scaled hR.balance hy.top hy.small)
  have hu (k : ℤ) : ‖(-1:ℂ)^k * Complex.I‖ = 1 := by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_I, one_mul]
  have h3' := h3.norm
  rw [hu] at h3'
  have h4' := h4.norm
  rw [hu] at h4'
  have he : ∀ᶠ n in atTop, (size P a (x n) : ℂ) * scaled P a z (x n) =
      size R b (x n) * scaled R b y (x n) := by
    filter_upwards [hx.top.eventually_ge_atTop T₁, hP.size_pos hx.top, hR.size_pos hx.top]
      with n e1 e2 e3
    rw [scaled, scaled, ← h.weight _ e1]
    change (size P a (x n) : ℂ) * (_ / (size P a (x n) : ℂ)) =
      (size R b (x n) : ℂ) * (_ / (size R b (x n) : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr e2.ne'),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr e3.ne')]
  have hr : ∀ᶠ n in atTop, size P a (x n) / size R b (x n) =
      ‖scaled R b y (x n)‖ / ‖scaled P a z (x n)‖ := by
    filter_upwards [he, hP.size_pos hx.top, hR.size_pos hx.top,
      h3'.eventually (lt_mem_nhds one_pos)] with n e1 e2 e3 e4
    have e5 := congrArg norm e1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg e2.le,
      Real.norm_of_nonneg e3.le] at e5
    rw [div_eq_div_iff e3.ne' e4.ne', e5, mul_comm]
  have hlim : Tendsto (fun n => x n * (size P a (x n) / size R b (x n) - 1)) atTop
      (𝓝 (-(height l^2/(2*K^2)) + height j^2/(2*K^2))) := by
    have h5 := (h2.sub h1).div h3' one_ne_zero
    rw [div_one, sub_neg_eq_add] at h5
    refine h5.congr' ?_
    filter_upwards [hr, h3'.eventually (lt_mem_nhds one_pos)] with n e1 e2
    rw [Pi.div_apply, e1]
    field_simp
    ring
  refine ⟨hlim,?_⟩
  have hone : Tendsto (fun n => size P a (x n) / size R b (x n)) atTop (𝓝 1) := by
    have h5 := h4'.div h3' one_ne_zero
    rw [div_one] at h5
    exact h5.congr' (hr.mono fun n e => e.symm)
  have h6 : Tendsto (fun n => ((size P a (x n) / size R b (x n) : ℝ):ℂ) * scaled P a z (x n))
      atTop (𝓝 (((1:ℝ):ℂ) * ((-1)^j*Complex.I))) :=
    ((Complex.continuous_ofReal.tendsto _).comp hone).mul h3
  have h7 : ((1:ℝ):ℂ) * ((-1)^j*Complex.I) = (-1)^l*Complex.I := by
    refine tendsto_nhds_unique h6 (h4.congr' ?_)
    filter_upwards [he, hR.size_pos hx.top] with n e1 e2
    have e3 := Complex.ofReal_ne_zero.mpr e2.ne'
    push_cast
    rw [div_mul_eq_mul_div, e1, mul_div_cancel_left₀ _ e3]
  rw [Complex.ofReal_one, one_mul] at h7
  exact mul_right_cancel₀ Complex.I_ne_zero h7

/-- Integers whose squares differ by a fixed nonzero number are bounded. -/
lemma bounded_of_sq_sub {A B m : ℤ} (hm : m ≠ 0) (h : A^2-B^2 = m) : |A| ≤ |m| := by
  have h1 : (A-B)*(A+B) = m := by rw [← h]; ring
  have h2 : A-B ≠ 0 := fun h0 => hm (by rw [← h1, h0, zero_mul])
  have h3 : A+B ≠ 0 := fun h0 => hm (by rw [← h1, h0, mul_zero])
  have h4 := Int.one_le_abs h2
  have h5 := Int.one_le_abs h3
  have h6 : |A-B| * |A+B| = |m| := by rw [← abs_mul, h1]
  have h7 : |2*A| ≤ |A-B| + |A+B| := by
    have := abs_add_le (A-B) (A+B)
    rwa [show A-B+(A+B) = 2*A by ring] at this
  rw [abs_mul, abs_two] at h7
  nlinarith

/-- **Common indices.** Infinitely many equations between single weights give any number of zeros
with the same index for both laws. -/
theorem Single.common (h : Single P R V c) (hV : V.Infinite) (hP : Framed P K a a')
    (hR : Framed R K b b') (N : ℕ) : ∃ (J : Finset ℤ), J.card = N ∧ ∀ j ∈ J,
      ∃ (z y : ℝ → ℂ) (C T₁ : ℝ), Common P R a b j j z y C T₁ := by
  classical
  obtain ⟨x,hx,hy⟩ := exists_times hP hR
  have hK := hP.ends.pos
  -- the integer attached to one equation
  obtain ⟨w₀,hw₀⟩ := hV.nonempty
  obtain ⟨j₀,l₀,z₀,y₀,C₀,T₀,-,h₀⟩ := h.family hP hR {w₀} (by simpa using hw₀)
  set s₀ : {w // w ∈ ({w₀} : Finset ℂ)} := ⟨w₀,by simp⟩
  obtain ⟨m,hm⟩ : ∃ m : ℤ, m = (2*j₀ s₀+1)^2-(2*l₀ s₀+1)^2 := ⟨_,rfl⟩
  have hD {j l : ℤ} {z y : ℝ → ℂ} {C T₁ : ℝ} (h1 : Common P R a b j l z y C T₁) :
      (2*j+1)^2-(2*l+1)^2 = m := by
    have h2 := tendsto_nhds_unique (h1.ratio hP hR hx hy).1 ((h₀ s₀).ratio hP hR hx hy).1
    have h3 : height j^2-height l^2 = height (j₀ s₀)^2-height (l₀ s₀)^2 := by
      field_simp at h2
      linarith
    have h4 : (((2*j+1)^2-(2*l+1)^2 : ℤ):ℝ) = (m:ℝ) := by
      have hpi : Real.pi^2 ≠ 0 := by positivity
      rw [hm]
      push_cast
      simp only [height] at h3
      apply mul_right_cancel₀ hpi
      linear_combination 4*h3
    exact_mod_cast h4
  have hm0 : m = 0 := by
    by_contra hm0
    obtain ⟨S,hSV,hS⟩ := hV.exists_subset_card_eq ((Finset.Icc (-|m|) |m|).card+1)
    obtain ⟨j,l,z,y,C,T₁,hj,h1⟩ := h.family hP hR S fun w hw => hSV hw
    have h2 : Fintype.card {w // w ∈ S} ≤ (Finset.Icc (-|m|) |m|).card := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hj]
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨s,-,rfl⟩ := Finset.mem_image.mp hk
      have h3 := abs_le.mp (bounded_of_sq_sub hm0 (hD (h1 s)))
      have h4 := Int.one_le_abs hm0
      rw [Finset.mem_Icc]
      constructor <;> omega
    rw [Fintype.card_coe, hS] at h2
    omega
  obtain ⟨S,hSV,hS⟩ := hV.exists_subset_card_eq N
  obtain ⟨j,l,z,y,C,T₁,hj,h1⟩ := h.family hP hR S fun w hw => hSV hw
  have hjl (s) : j s = l s := by
    by_contra hne
    refine height_sq_ne hne ((h1 s).ratio hP hR hx hy).2 ?_
    have h2 := hD (h1 s)
    rw [hm0] at h2
    have h3 : ((2*(j s:ℝ)+1)^2-(2*(l s:ℝ)+1)^2) = 0 := by exact_mod_cast h2
    rw [height, height]
    linear_combination (Real.pi^2/4)*h3
  refine ⟨Finset.univ.image j, ?_, fun k hk => ?_⟩
  · rw [Finset.card_image_of_injective _ hj, Finset.card_univ, Fintype.card_coe, hS]
  · obtain ⟨s,-,rfl⟩ := Finset.mem_image.mp hk
    have h2 := h1 s
    rw [← hjl s] at h2
    exact ⟨_,_,_,_,h2⟩

end MMSE.Symm
