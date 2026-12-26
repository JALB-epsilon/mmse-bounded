import Bounded.Light
import Bounded.Path

/-! Two factors with opposite drifts: the coordinate orthogonal to the drift moves slowly. -/

noncomputable section
open Set Metric Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

-- Only affects how instances are unified, as in several files of Mathlib.
set_option backward.isDefEq.respectTransparency false

theorem logDeriv_shift (g : ℂ → ℂ → ℂ) (a s t z : ℂ) :
    logDeriv (shift g a s t) z = logDeriv (g t) (z - a * (t - s)) := by
  rw [logDeriv_apply, logDeriv_apply]
  congr 1
  exact deriv_comp_sub_const _ _ _

theorem deriv_logDeriv_shift (g : ℂ → ℂ → ℂ) (a s t z : ℂ) :
    deriv (logDeriv (shift g a s t)) z = deriv (logDeriv (g t)) (z - a * (t - s)) := by
  have h : logDeriv (shift g a s t) = fun z ↦ logDeriv (g t) (z - a * (t - s)) :=
    funext fun z ↦ logDeriv_shift g a s t z
  rw [h]
  exact deriv_comp_sub_const _ _ _

theorem logDeriv_twist {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U)
    (k : ℂ) {z : ℂ} (hz : z ∈ U) (h0 : G z ≠ 0) :
    logDeriv (fun z ↦ Complex.exp (k * z) * G z) z = k + logDeriv G z ∧
      deriv (logDeriv fun z ↦ Complex.exp (k * z) * G z) z = deriv (logDeriv G) z := by
  have h1 {w : ℂ} (hw : w ∈ U) (hw0 : G w ≠ 0) :
      logDeriv (fun z ↦ Complex.exp (k * z) * G z) w = k + logDeriv G w := by
    have he : HasDerivAt (fun z ↦ Complex.exp (k * z)) (Complex.exp (k * w) * (k * 1)) w :=
      ((hasDerivAt_id w).const_mul k).cexp
    rw [logDeriv_mul (f := fun z ↦ Complex.exp (k * z)) w (Complex.exp_ne_zero _) hw0 he.differentiableAt
      (hG.differentiableAt (hU.mem_nhds hw)), logDeriv_apply, he.deriv, mul_one,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  refine ⟨h1 hz h0, ?_⟩
  have h2 : logDeriv (fun z ↦ Complex.exp (k * z) * G z) =ᶠ[𝓝 z] fun z ↦ k + logDeriv G z := by
    filter_upwards [hU.mem_nhds hz,
      (hG.differentiableAt (hU.mem_nhds hz)).continuousAt.eventually_ne h0] with w hw hw0
    exact h1 hw hw0
  rw [h2.deriv_eq, deriv_const_add]

/-- Speed of a zero of the sum when both logarithmic derivatives are small. -/
theorem speed_bound {k e e' : ℝ} (hk : 0 < k) (hek : e ≤ k / 4) {P Q P' Q' A F₁ F₂ : ℂ}
    (hA : A ≠ 0) (hP : ‖P‖ ≤ e) (hQ : ‖Q‖ ≤ e) (hP' : ‖P'‖ ≤ e') (hQ' : ‖Q'‖ ≤ e')
    (h1 : F₁ = A * ((k + P) - (-k + Q)))
    (h2 : F₂ = A * (((k + P) + (-k + Q)) * ((k + P) - (-k + Q)) + (P' - Q'))) :
    ‖F₂ / (2 * F₁)‖ ≤ e + e' / k := by
  set d : ℂ := (k + P) - (-k + Q) with hd
  have hdn : k ≤ ‖d‖ := by
    have h3 : d = ((2 * k : ℝ) : ℂ) - (Q - P) := by rw [hd]; push_cast; ring
    have h4 := norm_sub_norm_le ((2 * k : ℝ) : ℂ) (Q - P)
    rw [← h3, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
    linarith [norm_sub_le Q P]
  have hd0 : d ≠ 0 := norm_pos_iff.mp (hk.trans_le hdn)
  have h5 : F₂ / (2 * F₁) = ((P + Q) + (P' - Q') / d) / 2 := by
    rw [h1, h2]
    field_simp
    ring
  have he' : 0 ≤ e' := (norm_nonneg _).trans hP'
  have h6 : ‖(P' - Q') / d‖ ≤ 2 * e' / k := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by linarith)) hk hdn
  rw [h5, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  calc _ ≤ ‖P + Q‖ + ‖(P' - Q') / d‖ := norm_add_le _ _
    _ ≤ (e + e) + 2 * e' / k := add_le_add ((norm_add_le _ _).trans (add_le_add hP hQ)) h6
    _ = _ := by ring

end MMSE.Bounded

namespace MMSE.Motion

/-- Two lists of points together. -/
theorem ListContinuous.sum {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ → ι → ℝ}
    {q : ℝ → κ → ℝ} {I : Set ℝ} (hp : ListContinuous p I) (hq : ListContinuous q I) :
    ListContinuous (fun t ↦ Sum.elim (p t) (q t)) I := fun ψ hψ ↦ by
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using (hp ψ hψ).add (hq ψ hψ)

theorem Relabels.sum {ι κ : Type*} [Fintype ι] [Fintype κ] {p p' : ℝ → ι → ℝ}
    {q q' : ℝ → κ → ℝ} {t : ℝ} (hp : Relabels p p' t) (hq : Relabels q q' t) :
    Relabels (fun t ↦ Sum.elim (p t) (q t)) (fun t ↦ Sum.elim (p' t) (q' t)) t := by
  filter_upwards [hp, hq] with s h1 h2 ψ
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h1 ψ, h2 ψ]

theorem load_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ℝ) (p : ι → ℝ) (q : κ → ℝ)
    (s : ℝ) : load a (Sum.elim p q) s = load a p s + load a q s := by
  simp only [load, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end MMSE.Motion

namespace MMSE.Bounded

set_option backward.isDefEq.respectTransparency false

variable {g₁ g₂ : ℂ → ℂ → ℂ} {I : Set ℂ} {c : ℂ} {k r t₀ t₁ M J Φ b α B : ℝ} {N : ℕ}
  {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {Z : ℝ → ℂ} {ℓ : ℂ →L[ℝ] ℝ}

theorem opposite_coordinate (hk : 0 < k) (hr : 0 < r) (hI : IsOpen I) (hab : t₀ ≤ t₁)
    (hτ : k * (t₁ - t₀) ≤ r / 2) (hsub : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I)
    (hg₁ : Heat g₁ k 0 I (ball c (5 * r))) (hg₂ : Heat g₂ (-k) 0 I (ball c (5 * r)))
    (hb0 : 0 ≤ b)
    (hr₁ : ∀ t ∈ Icc t₀ t₁, Represented (shift g₁ k t₀ t) c (3 * r) N b)
    (hr₂ : ∀ t ∈ Icc t₀ t₁, Represented (shift g₂ (-k) t₀ t) c (3 * r) N b)
    (hφ : Coordinate φ L c (2 * r) M J Φ) (hJ : 0 ≤ J) (hℓ : ∀ z ∈ closedBall c r, φ z = ℓ (z - c))
    (hℓr : ∀ x : ℝ, ℓ x = 0) (hℓ1 : ∀ w, |ℓ w| ≤ ‖w‖) (hα : 0 < α)
    (hB : B = b + 2 * N / (3 * r - 2 * r)) (hsmall : B + M / α ≤ k / 4)
    (hf : ∀ t ∈ Icc t₀ t₁, ∃ z ∈ ball c (5 * r),
      Complex.exp (k * z) * g₁ t z + Complex.exp (-k * z) * g₂ t z ≠ 0)
    (hZ : ContinuousOn Z (Icc t₀ t₁)) (hZc : ∀ t ∈ Icc t₀ t₁, Z t ∈ closedBall c (r / 2))
    (hZ0 : ∀ t ∈ Icc t₀ t₁,
      Complex.exp (k * Z t) * g₁ t (Z t) + Complex.exp (-k * Z t) * g₂ t (Z t) = 0) :
    ℓ (Z t₀ - Z t₁) ≤ (M ^ 2 / (4 * α) + (M * B + N * (J / 2)) +
      (B + M / α + (B / r + (M / α) ^ 2) / k)) * (t₁ - t₀) +
        8 * N * α * log (1 + 4 * Φ / α) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hφ.norm_le c)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound c)
  have hB0 : 0 ≤ B := by
    have : 0 < 3 * r - 2 * r := by linarith
    rw [hB]; positivity
  -- the shifted factors have no drift
  let I' := I ∩ {t : ℂ | k * ‖t - t₀‖ < 2 * r}
  have hI' : IsOpen I' := hI.inter (isOpen_lt (by fun_prop) continuous_const)
  have htime {t : ℝ} (ht : t ∈ Icc t₀ t₁) : k * |t - t₀| ≤ r / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk.le).trans hτ
  have hsub' : ∀ t ∈ Icc t₀ t₁, (t : ℂ) ∈ I' := fun t ht ↦ ⟨hsub t ht, by
    rw [mem_setOf_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [htime ht]⟩
  have hmove {σ : ℂ} (hσ : ‖σ‖ = k) : ∀ t ∈ I', ∀ z ∈ ball c (3 * r),
      z - σ * (t - t₀) ∈ ball c (5 * r) := fun t ht z hz ↦ by
    rw [mem_ball_iff_norm] at hz ⊢
    have h1 : k * ‖t - t₀‖ < 2 * r := ht.2
    calc _ = ‖(z - c) - σ * (t - t₀)‖ := by congr 1; ring
      _ ≤ ‖z - c‖ + k * ‖t - t₀‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul, hσ])
      _ < _ := by linarith
  have hk1 : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hk2 : ‖-(k : ℂ)‖ = k := by rw [norm_neg, hk1]
  have hres {g : ℂ → ℂ → ℂ} {σ : ℂ} (hg : Heat g σ 0 I (ball c (5 * r))) :
      Heat g σ 0 I' (ball c (5 * r)) :=
    ⟨⟨hg.joint.cont.mono (prod_mono inter_subset_left subset_rfl),
      fun z hz ↦ (hg.joint.time z hz).mono inter_subset_left,
      fun t ht ↦ hg.joint.space t ht.1⟩, fun t ht ↦ hg.eq t ht.1⟩
  have hu₁ := (hres hg₁).shift hI' isOpen_ball (hmove hk1)
  have hu₂ := (hres hg₂).shift hI' isOpen_ball (hmove hk2)
  obtain ⟨x₁, E₁, hE₁, hc₁, hb₁, hd₁, hl₁⟩ := hu₁.exists_cloud hI' hsub' (by positivity)
    (by linarith : 2 * r < 3 * r) hb0 hr₁ hφ
  obtain ⟨x₂, E₂, hE₂, hc₂, hb₂, hd₂, hl₂⟩ := hu₂.exists_cloud hI' hsub' (by positivity)
    (by linarith : 2 * r < 3 * r) hb0 hr₂ hφ
  -- the sum
  set f : ℂ → ℂ → ℂ := fun t z ↦ twist k g₁ t z + twist (-k) g₂ t z with hfdef
  have hfh : Heat f 0 (-((k : ℂ) ^ 2 / 2)) I (ball c (5 * r)) := by
    have h2 := hg₂.twist isOpen_ball
    rw [neg_sq] at h2
    exact (hg₁.twist isOpen_ball).add h2 hI isOpen_ball
  have hE₃ := finite_irregular (ρ₁ := r / 2) hfh.joint hI (by positivity) hsub fun t ht ↦
    exists_radius_of_ne (hfh.joint.space t (hsub t ht)) (by linarith) (hf t ht)
  -- the coordinate of the path agrees for both shifts
  have hshift {t : ℝ} (ht : t ∈ Icc t₀ t₁) {σ : ℝ} (hσ : |σ| = k) :
      Z t + σ * (t - t₀) ∈ closedBall c r ∧ φ (Z t + σ * (t - t₀)) = ℓ (Z t - c) := by
    have h1 : Z t + σ * (t - t₀) ∈ closedBall c r := by
      have h2 := mem_closedBall_iff_norm.mp (hZc t ht)
      rw [mem_closedBall_iff_norm]
      calc _ = ‖(Z t - c) + ((σ * (t - t₀) : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
        _ ≤ ‖Z t - c‖ + k * |t - t₀| := (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ])
        _ ≤ r := by linarith [htime ht]
    refine ⟨h1, ?_⟩
    rw [hℓ _ h1, show Z t + σ * (t - t₀) - c = (Z t - c) + ((σ * (t - t₀) : ℝ) : ℂ) by
      push_cast; ring, map_add, hℓr, add_zero]
  have hσ1 : |k| = k := abs_of_pos hk
  have hσ2 : |-k| = k := by rw [abs_neg, hσ1]
  set C := M ^ 2 / (4 * α) + (M * B + N * (J / 2)) +
      (B + M / α + (B / r + (M / α) ^ 2) / k) with hC
  have hC2 : 0 ≤ B + M / α + (B / r + (M / α) ^ 2) / k := by positivity
  have hC1 : 0 ≤ M ^ 2 / (4 * α) + (M * B + N * (J / 2)) := by positivity
  have key := cloud_projection (p := fun t ↦ Sum.elim (x₁ t) (x₂ t))
    (x := fun t ↦ ℓ (Z t - c)) (D := 2 * Φ) (C := C) (E := E₁ ∪ E₂ ∪
      {t ∈ Icc t₀ t₁ | ¬Regular f c (r / 2) (5 * r) t})
    hα (by positivity) hab ((hE₁.union hE₂).union hE₃) (hc₁.sum hc₂)
    (ℓ.continuous.comp_continuousOn (hZ.sub continuousOn_const))
    (fun t ht i ↦ ?_) (fun t ht hn ↦ ?_)
  · rw [Fintype.card_sum, Fintype.card_fin, ← map_sub,
      show Z t₀ - c - (Z t₁ - c) = Z t₀ - Z t₁ by ring] at key
    refine key.trans (le_of_eq ?_)
    push_cast
    ring_nf
  · have h1 : |ℓ (Z t - c)| ≤ Φ := by rw [← (hshift ht hσ1).2]; exact hφ.bound _
    refine (abs_sub _ _).trans ?_
    rcases i with i | i
    · exact (add_le_add h1 (hb₁ t ht i)).trans_eq (two_mul Φ).symm
    · exact (add_le_add h1 (hb₂ t ht i)).trans_eq (two_mul Φ).symm
  · have htI := Ioo_subset_Icc_self ht
    simp only [mem_union, not_or] at hn
    obtain ⟨q₁, z₁, d₁, F₁, hq₁, hz₁, hdb₁, hF₁, hFb₁, hv₁, -⟩ := hl₁ t ht hn.1.1
    obtain ⟨q₂, z₂, d₂, F₂, hq₂, hz₂, hdb₂, hF₂, hFb₂, hv₂, -⟩ := hl₂ t ht hn.1.2
    refine ⟨fun s ↦ Sum.elim (q₁ s) (q₂ s), hq₁.sum hq₂, fun hload ↦ ?_,
      Sum.elim (fun i ↦ L (z₁ i) (d₁ i + ∑ j, F₁ i j) - L (z₁ i) 0)
        (fun i ↦ L (z₂ i) (d₂ i + ∑ j, F₂ i j) - L (z₂ i) 0), ?_, fun s hs ↦ ?_⟩
    · -- the path between the points
      have hreg : Regular f c (r / 2) (5 * r) t := by
        by_contra hcon; exact hn.2 ⟨htI, hcon⟩
      rw [load_sum, hq₁.load, hq₂.load] at hload
      have hp₁ := load_nonneg hα (x₁ t) (ℓ (Z t - c))
      have hp₂ := load_nonneg hα (x₂ t) (ℓ (Z t - c))
      -- both factors at the path
      have hfac {g : ℂ → ℂ → ℂ} {σ : ℝ} (hσ : |σ| = k) {x : ℝ → Fin N → ℝ}
          (hld : load α (x t) (ℓ (Z t - c)) ≤ 1)
          (hd : ∃ (R : ℝ) (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), n ≤ N ∧ 2 * r < R ∧ R < 3 * r ∧
            IsList (shift g σ t₀ t) (ball c (3 * r)) c R p h ∧
            x t = pad N 0 (fun i ↦ φ (p i)) ∧
            ∀ z, dist z c ≤ 2 * r → ‖logDeriv h z‖ ≤ b + 2 * N / (3 * r - 2 * r)) :
          g t (Z t) ≠ 0 ∧ ‖logDeriv (g t) (Z t)‖ ≤ B + M / α ∧
            ‖deriv (logDeriv (g t)) (Z t)‖ ≤ B / r + (M / α) ^ 2 := by
        obtain ⟨R, n, p, h, hnN, hR1, hR2, hl, hx, hh⟩ := hd
        obtain ⟨hw, hwφ⟩ := hshift htI hσ
        set w := Z t + σ * (t - t₀) with hwdef
        have hback : w - σ * (t - t₀) = Z t := by rw [hwdef]; ring
        have hwr : dist w c ≤ r := mem_closedBall.mp hw
        rw [hx, ← hwφ] at hld
        obtain ⟨e1, e2, e3⟩ := hl.light (δ := r) isOpen_ball (closedBall_subset_ball hR2) hφ hnN hα
          (closedBall_subset_closedBall (by linarith) hw) hld
          ((hh w (by linarith)).trans_eq hB.symm)
        have e4 := e3 hr (closedBall_subset_closedBall' (by linarith)) fun z hz ↦
          (hh z ((dist_triangle z w c).trans (by linarith [mem_closedBall.mp hz]))).trans_eq hB.symm
        rw [logDeriv_shift, hback] at e2
        rw [deriv_logDeriv_shift, hback] at e4
        refine ⟨?_, e2, e4⟩
        have e5 : shift g σ t₀ t w = g t (Z t) := by unfold shift; rw [hback]
        rwa [← e5]
      obtain ⟨a1, a2, a3⟩ := hfac hσ1 (by linarith) (hd₁ t htI)
      obtain ⟨b1, b2, b3⟩ := hfac (g := g₂) hσ2 (by linarith) (by
        push_cast; exact hd₂ t htI)
      have hZb : Z t ∈ ball c (5 * r) :=
        closedBall_subset_ball (by linarith) (hZc t htI)
      have hs₁ := hg₁.joint.space t (hsub t htI)
      have hs₂ := hg₂.joint.space t (hsub t htI)
      have hA := (hg₁.twist isOpen_ball).joint.space t (hsub t htI)
      have hB' := (hg₂.twist isOpen_ball).joint.space t (hsub t htI)
      have hA0 : twist k g₁ t (Z t) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) a1
      obtain ⟨r1, r2⟩ := ratio_at_zero isOpen_ball hA hB' hZb hA0 (hZ0 t htI)
      have t1 := logDeriv_twist isOpen_ball hs₁ k hZb a1
      have t2 := logDeriv_twist isOpen_ball hs₂ (-k) hZb b1
      have t1' : logDeriv (twist k g₁ t) (Z t) = k + logDeriv (g₁ t) (Z t) := t1.1
      have t1'' : deriv (logDeriv (twist k g₁ t)) (Z t) = deriv (logDeriv (g₁ t)) (Z t) := t1.2
      have t2' : logDeriv (twist (-k) g₂ t) (Z t) = -k + logDeriv (g₂ t) (Z t) := t2.1
      have t2'' : deriv (logDeriv (twist (-k) g₂ t)) (Z t) = deriv (logDeriv (g₂ t)) (Z t) := t2.2
      rw [t1', t2'] at r1
      rw [t1', t2', t1'', t2''] at r2
      have hsp := speed_bound hk hsmall hA0 a2 b2 a3 b3 r1 r2
      obtain ⟨-, hv⟩ := hfh.path_deriv hI (by positivity) (hsub t htI) hreg
        (hZ.continuousAt (Icc_mem_nhds ht.1 ht.2)) (mem_closedBall.mp (hZc t htI))
        (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hZ0 s hs)
      refine ⟨_, ℓ.hasFDerivAt.comp_hasDerivAt t (hv.sub_const c), ?_⟩
      have h3 := (abs_le.mp ((hℓ1 (-(deriv (deriv (f t)) (Z t) / (2 * deriv (f t) (Z t))) - 0)))).1
      rw [sub_zero, norm_neg] at h3
      rw [sub_zero]
      have h4 : ‖deriv (deriv (f t)) (Z t) / (2 * deriv (f t) (Z t))‖ ≤ _ := hsp
      linarith
    · rintro (i | i)
      · exact hv₁ i
      · exact hv₂ i
    · -- forces within each list
      have hforce {q : ℝ → Fin N → ℝ} {z d : Fin N → ℂ} {F : Fin N → Fin N → ℂ}
          (hz : ∀ i, q t i = φ (z i)) (hd : ∀ i, ‖d i‖ ≤ b + 2 * N / (3 * r - 2 * r))
          (hF : ∀ i j, F i j = -F j i) (hFb : ∀ i j, ‖z i - z j‖ * ‖F i j‖ ≤ 1)
          (hs : load α (q t) s ≤ 1) :
          -(C * load α (q t) s) ≤
            ∑ i, weight α (s - q t i) * (L (z i) (d i + ∑ j, F i j) - L (z i) 0) := by
        have h1 := project_force (p := q t) (z := z) (d := d) (F := F) (L := fun i ↦ L (z i))
          (B := B) (A := 1) (M := M) (J := J)
          (v := fun i ↦ L (z i) (d i + ∑ j, F i j) - L (z i) 0) hM hJ
          (fun i ↦ (hd i).trans_eq hB.symm) hF hFb
          (fun i j ↦ by rw [hz, hz]; exact hφ.sub_le _ _) (fun i ↦ hφ.norm_le _)
          (fun i j ↦ hφ.lip _ _) (fun i ↦ by simp)
        have h2 := h1.control hα (by positivity) s hs
        rw [Fintype.card_fin, mul_one, mul_one] at h2
        refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (load_nonneg hα _ _))) h2
        rw [hC]; linarith
      rw [load_sum] at hs ⊢
      have hp₁ := load_nonneg hα (q₁ t) s
      have hp₂ := load_nonneg hα (q₂ t) s
      have f1 := hforce hz₁ hdb₁ hF₁ hFb₁ (by linarith)
      have f2 := hforce hz₂ hdb₂ hF₂ hFb₂ (by linarith)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith

end MMSE.Bounded
