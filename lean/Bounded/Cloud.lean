import Motion.Drift

/-! The estimates for the running maximum, for lists of points without fixed labels.

The list of points only has to be continuous as a multiset. Labels that are
differentiable are needed near each time outside a finite set. -/

noncomputable section
open Real Set Filter Topology

namespace MMSE.Motion

variable {ι : Type*} [Fintype ι] {a R C D A B k κ t t₀ t₁ : ℝ}
  {p : ℝ → ι → ℝ} {x g : ℝ → ℝ} {E : Set ℝ}

/-- Two lists with the same sums, that is, the same points with multiplicity. -/
def SameList (q p : ι → ℝ) : Prop := ∀ ψ : ℝ → ℝ, ∑ i, ψ (q i) = ∑ i, ψ (p i)

theorem SameList.load {q p : ι → ℝ} (h : SameList q p) (a s : ℝ) : load a q s = load a p s :=
  h fun x ↦ weight a (s - x)

theorem SameList.envelope {q p : ι → ℝ} (h : SameList q p) (a R x : ℝ) :
    envelope a R q x = envelope a R p x := by
  have h1 (s : ℝ) : potential a q s = potential a p s := by
    unfold potential
    rw [h fun x ↦ kernel a (s - x)]
  simp only [Motion.envelope, h1]

/-- The multiset of points is continuous in time. -/
def ListContinuous (p : ℝ → ι → ℝ) (I : Set ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, Continuous ψ → ContinuousOn (fun t ↦ ∑ i, ψ (p t i)) I

/-- `q` is a relabelling of `p` near the time `t`. -/
def Relabels (q p : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, SameList (q s) (p s)

theorem kernel_lipschitz (ha : 0 < a) (x y : ℝ) : |kernel a x - kernel a y| ≤ 4 * |x - y| := by
  refine (kernel_sub ha x y).trans ?_
  have h : log (1 + |x - y| / a) ≤ |x - y| / a := by
    have := log_le_sub_one_of_pos (show 0 < 1 + |x - y| / a by positivity)
    linarith
  calc 4 * a * log (1 + |x - y| / a) ≤ 4 * a * (|x - y| / a) := by gcongr
    _ = _ := by field_simp

theorem ListContinuous.envelope {I : Set ℝ} (hp : ListContinuous p I) (ha : 0 < a) (R : ℝ)
    (hx : ContinuousOn x I) : ContinuousOn (fun t ↦ envelope a R (p t) (x t)) I := by
  rw [continuousOn_iff_continuous_restrict]
  let G := fun (t : I) (u : ℝ) ↦ potential a (p t) (x t + u)
  apply isCompact_Icc.continuous_sSup (f := G)
  have h₁ : Continuous (fun y : I × ℝ ↦ x y.1 + y.2) :=
    (hx.restrict.comp continuous_fst).add continuous_snd
  refine h₁.sub (continuous_iff_continuousAt.mpr fun ⟨t, u⟩ ↦ ?_)
  -- compare with the sum at a fixed point
  have h2 : ContinuousAt (fun y : I × ℝ ↦ ∑ i, kernel a (x t + u - p y.1 i)) (t, u) := by
    have h3 := (hp (fun z ↦ kernel a (x t + u - z))
      ((continuous_kernel ha).comp (continuous_const.sub continuous_id))).restrict
    exact (h3.comp continuous_fst).continuousAt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero] at h2 ⊢
  have h4 : Tendsto (fun y : I × ℝ ↦ (Fintype.card ι : ℝ) * (4 * |x y.1 + y.2 - (x t + u)|))
      (𝓝 (t, u)) (𝓝 0) := by
    have h5 : Continuous fun y : I × ℝ ↦
        (Fintype.card ι : ℝ) * (4 * |x y.1 + y.2 - (x t + u)|) := by fun_prop
    simpa using h5.tendsto (t, u)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ ?_) (by simpa using h4.add h2)
  refine (dist_triangle _ (∑ i, kernel a (x t + u - p y.1 i)) _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |kernel a (x y.1 + y.2 - p y.1 i) - kernel a (x t + u - p y.1 i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, 4 * |x y.1 + y.2 - (x t + u)| := Finset.sum_le_sum fun i _ ↦ by
        refine (kernel_lipschitz ha _ _).trans (le_of_eq ?_)
        congr 2; ring
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem Touch.congr {f f' : ℝ → ℝ} {c : ℝ} (h : Touch f t c) (he : f =ᶠ[𝓝 t] f') :
    Touch f' t c := by
  obtain ⟨u, v, hu, hv, hf, hl⟩ := h
  refine ⟨u, v, hu, hv, he.eq_of_nhds.symm.trans hf, ?_⟩
  filter_upwards [hl, he] with s hs hs'
  rwa [← hs']

theorem Relabels.envelope {q : ℝ → ι → ℝ} (h : Relabels q p t) (a R : ℝ) (x : ℝ → ℝ) :
    (fun s ↦ envelope a R (q s) (x s)) =ᶠ[𝓝 t] fun s ↦ envelope a R (p s) (x s) := by
  filter_upwards [h] with s hs using hs.envelope a R (x s)

theorem Relabels.load {q : ℝ → ι → ℝ} (h : Relabels q p t) (a s : ℝ) :
    load a (q t) s = load a (p t) s := (Filter.Eventually.self_of_nhds h).load a s

/-- Displacement of a path through points without labels. -/
theorem cloud_projection (ha : 0 < a) (hD : 0 ≤ D) (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ListContinuous p (Icc t₀ t₁)) (hx : ContinuousOn x (Icc t₀ t₁))
    (hb : ∀ t ∈ Icc t₀ t₁, ∀ i, |x t - p t i| ≤ D)
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ q : ℝ → ι → ℝ, Relabels q p t ∧ SparseSpeed a C q x t ∧
      ∃ v : ι → ℝ, (∀ i, HasDerivAt (fun y ↦ q y i) (v i) t) ∧
        ∀ s, load a (q t) s ≤ 1 →
          -(C * load a (q t) s) ≤ ∑ i, weight a (s - q t i) * v i) :
    x t₀ - x t₁ ≤ C * (t₁ - t₀) + 4 * Fintype.card ι * a * log (1 + 2 * D / a) := by
  set R := 1 + D + 2 * a * Fintype.card ι with hRdef
  have hr : 0 < R := by positivity
  have hleft (t : ℝ) (ht : t ∈ Icc t₀ t₁) : load a (p t) (x t + -R) < 1 :=
    small_left ha fun i ↦ by linarith [le_abs_self (x t - p t i), hb t ht i]
  have htest : ∀ t ∈ Ioo t₀ t₁, t ∉ E →
      Touch (fun y ↦ Motion.envelope a R (p y) (x y)) t C := by
    intro t ht hn
    obtain ⟨q, hq, hxv, v, hv, hforce⟩ := h t ht hn
    refine (touch_projection (p := q) (x := x) (v := v) ha hr ?_ hv
      (hx.continuousAt (Icc_mem_nhds ht.1 ht.2)) hxv hforce).congr (hq.envelope a R x)
    rw [hq.load]
    exact hleft t (Ioo_subset_Icc_self ht)
  have heq := compare_finite he hab (hp.envelope ha R hx) htest
  refine (offset (p := p t₀) (q := p t₁) (x := x t₀) (y := x t₁) (D := 2 * D) ha hr
    fun i ↦ ?_).trans (add_le_add_left heq _)
  exact (abs_sub _ _).trans (by
    linarith [hb t₀ (left_mem_Icc.mpr hab) i, hb t₁ (right_mem_Icc.mpr hab) i])

/-- Growth of the lag when the path moves slower than the drift of the points. -/
theorem cloud_drift (ha : 0 < a) (hr : 0 < R) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hab : t₀ ≤ t₁) (he : E.Finite)
    (hp : ListContinuous p (Icc t₀ t₁))
    (hx : ContinuousOn x (Icc t₀ t₁)) (hg : ContinuousOn g (Icc t₀ t₁))
    (hl : ∀ t ∈ Icc t₀ t₁, load a (p t) (x t + -R) < 1)
    (h : ∀ t ∈ Ioo t₀ t₁, t ∉ E → ∃ (q : ℝ → ι → ℝ) (v : ι → ℝ) (w y : ℝ), Relabels q p t ∧
      (∀ i, HasDerivAt (fun s ↦ q s i) (v i) t) ∧ Forces A B (q t) (fun i ↦ v i - k) ∧
      HasDerivAt x w t ∧ A / (4 * a) + B + κ ≤ k - w ∧
      HasDerivAt g y t ∧ y ≤ κ * min 1 (load a (p t) (x t))) :
    g t₁ - g t₀ ≤ (envelope a R (p t₁) (x t₁) - x t₁) -
      (envelope a R (p t₀) (x t₀) - x t₀) := by
  have hc := ((hp.envelope ha R hx).sub hx).sub hg
  have hh := compare_finite (c := 0) he hab hc (by
    intro t ht hn
    obtain ⟨q, v, w, y, hq, hv, hf, hw, hlw, hy, hly⟩ := h t ht hn
    refine (drift_contact (p := q) ha hr hA hκ ?_ hv hf hw hlw hy ?_).congr ?_
    · rw [hq.load]; exact hl t (Ioo_subset_Icc_self ht)
    · rw [hq.load]; exact hly
    · filter_upwards [hq.envelope a R x] with s hs
      rw [hs])
  beta_reduce at hh
  linarith

end MMSE.Motion
