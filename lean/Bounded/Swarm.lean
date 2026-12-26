import Bounded.Cloud
import Bounded.Contact

/-! Points without drift, seen from a path that moves to one side. The lag of the running
maximum is monotone along such a path, and its growth controls the load on the path. -/

noncomputable section
open Set Real Filter Topology MMSE.Motion

namespace MMSE.Bounded

/-- Points in a bounded interval with velocities given by pair forces, off finitely many times. -/
structure Swarm {N : ℕ} (A B Φ : ℝ) (y : ℝ → Fin N → ℝ) (S₀ S₁ : ℝ) : Prop where
  cont : ListContinuous y (Icc S₀ S₁)
  bound : ∀ t ∈ Icc S₀ S₁, ∀ i, |y t i| ≤ Φ
  forces : ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Ioo S₀ S₁, t ∉ E → ∃ (q : ℝ → Fin N → ℝ) (v : Fin N → ℝ),
    Relabels q y t ∧ (∀ i, HasDerivAt (fun s ↦ q s i) (v i) t) ∧ Forces A B (q t) v

variable {N : ℕ} {A B Φ S₀ S₁ t₀ t₁ a κ X R : ℝ} {y : ℝ → Fin N → ℝ} {x g g' : ℝ → ℝ} {F : Set ℝ}

theorem forces_neg_vel {p v : Fin N → ℝ} (h : Forces A B p v) : Forces A B p (-v) := by
  obtain ⟨d, F, hd, hf, hb, hv⟩ := h
  refine ⟨-d, fun i j ↦ -F i j, fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact hd i,
    fun i j ↦ congrArg Neg.neg (hf i j), fun i j ↦ by rw [abs_neg]; exact hb i j, fun i ↦ ?_⟩
  rw [Pi.neg_apply, hv i, Finset.sum_neg_distrib, Pi.neg_apply]
  ring

theorem Swarm.reverse (h : Swarm A B Φ y S₀ S₁) :
    Swarm A B Φ (fun t ↦ y (-t)) (-S₁) (-S₀) := by
  have hm {t : ℝ} (ht : t ∈ Icc (-S₁) (-S₀)) : -t ∈ Icc S₀ S₁ :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨E, hE, hf⟩ := h.forces
  refine ⟨fun ψ hψ ↦ (h.cont ψ hψ).comp continuousOn_neg fun t ht ↦ hm ht,
    fun t ht ↦ h.bound _ (hm ht), Neg.neg '' E, hE.image _, fun t ht hn ↦ ?_⟩
  obtain ⟨q, v, hq, hv, hF⟩ := hf (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    fun hE ↦ hn ⟨-t, hE, neg_neg t⟩
  refine ⟨fun s ↦ q (-s), -v, (continuous_neg.tendsto t).eventually hq, fun i ↦ ?_, forces_neg_vel hF⟩
  simpa using (hv i).comp t (hasDerivAt_neg t)

/-- The lag decreases along a path moving to the left. -/
theorem Swarm.lag_left (h : Swarm A B Φ y S₀ S₁) (ha : 0 < a) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hab : t₀ ≤ t₁) (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hF : F.Finite)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hX : ∀ t ∈ Icc t₀ t₁, x t ≤ X)
    (hR0 : 0 < R) (hR : X + Φ + 2 * a * N ≤ R)
    (hxd : ∀ t ∈ Ioo t₀ t₁, t ∉ F → ∃ w, HasDerivAt x w t ∧ A / (4 * a) + B + κ ≤ -w)
    (hg : ContinuousOn g (Icc t₀ t₁)) (hgd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt g (g' t) t)
    (hgl : ∀ t ∈ Ioo t₀ t₁, g' t ≤ κ * min 1 (load a (y t) (x t))) :
    g t₁ - g t₀ ≤ lag a R (y t₀) (x t₀) - lag a R (y t₁) (x t₁) := by
  have hsub : Icc t₀ t₁ ⊆ Icc S₀ S₁ := Icc_subset_Icc h0 h1
  obtain ⟨E, hE, hf⟩ := h.forces
  have key := cloud_drift (k := 0) (A := A) (B := B) (E := E ∪ F) ha hR0 hA hκ hab (hE.union hF)
    (fun ψ hψ ↦ (h.cont ψ hψ).mono hsub) hx hg (fun t ht ↦ small_left ha fun i ↦ by
      rw [Fintype.card_fin]
      linarith [hX t ht, (abs_le.mp (h.bound t (hsub ht) i)).1]) fun t ht hn ↦ by
      rw [mem_union, not_or] at hn
      obtain ⟨q, v, hq, hv, hF⟩ := hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hn.1
      obtain ⟨w, hw, hw'⟩ := hxd t ht hn.2
      exact ⟨q, v, w, g' t, hq, hv, by simpa only [sub_zero] using hF, hw, by linarith,
        hgd t ht, hgl t ht⟩
  unfold lag
  linarith

/-- The lag increases along a path moving to the right. -/
theorem Swarm.lag_right (h : Swarm A B Φ y S₀ S₁) (ha : 0 < a) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hab : t₀ ≤ t₁) (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hF : F.Finite)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hX : ∀ t ∈ Icc t₀ t₁, x t ≤ X)
    (hR0 : 0 < R) (hR : X + Φ + 2 * a * N ≤ R)
    (hxd : ∀ t ∈ Ioo t₀ t₁, t ∉ F → ∃ w, HasDerivAt x w t ∧ A / (4 * a) + B + κ ≤ w)
    (hg : ContinuousOn g (Icc t₀ t₁)) (hgd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt g (g' t) t)
    (hgl : ∀ t ∈ Ioo t₀ t₁, g' t ≤ κ * min 1 (load a (y t) (x t))) :
    g t₁ - g t₀ ≤ lag a R (y t₁) (x t₁) - lag a R (y t₀) (x t₀) := by
  have hm {t : ℝ} (ht : t ∈ Icc (-t₁) (-t₀)) : -t ∈ Icc t₀ t₁ :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm' {t : ℝ} (ht : t ∈ Ioo (-t₁) (-t₀)) : -t ∈ Ioo t₀ t₁ :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key := h.reverse.lag_left (x := fun t ↦ x (-t)) (g := fun t ↦ -g (-t))
    (g' := fun t ↦ g' (-t)) (F := Neg.neg '' F) ha hA hκ (neg_le_neg hab) (neg_le_neg h1)
    (neg_le_neg h0) (hF.image _) (hx.comp continuousOn_neg fun t ht ↦ hm ht)
    (fun t ht ↦ hX _ (hm ht)) hR0 hR (fun t ht hn ↦ by
      obtain ⟨w, hw, hw'⟩ := hxd (-t) (hm' ht) fun hE ↦ hn ⟨-t, hE, neg_neg t⟩
      exact ⟨-w, by simpa using hw.comp t (hasDerivAt_neg t), by linarith⟩)
    (hg.comp continuousOn_neg fun t ht ↦ hm ht).neg
    (fun t ht ↦ by simpa using ((hgd (-t) (hm' ht)).comp t (hasDerivAt_neg t)).neg)
    fun t ht ↦ hgl _ (hm' ht)
  simp only [neg_neg] at key
  linarith

/-- Size of the lag. -/
theorem abs_lag_le (ha : 0 < a) (hR : 0 < R) (p : Fin N → ℝ) (hp : ∀ i, |p i| ≤ Φ) {z : ℝ}
    (hz : |z| ≤ X) :
    |lag a R p z| ≤ N * (4 * a * log (1 + (X + R + Φ) / a)) := by
  have hk {s : ℝ} (hs : |s| ≤ X + R + Φ) :
      |kernel a s| ≤ 4 * a * log (1 + (X + R + Φ) / a) := by
    have h1 := kernel_sub ha s 0
    have h2 : kernel a 0 = 0 := by unfold kernel; simp
    rw [h2, sub_zero, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity))
    gcongr
  have hsum {s : ℝ} (hs : |s| ≤ X + R) :
      |∑ i, kernel a (s - p i)| ≤ N * (4 * a * log (1 + (X + R + Φ) / a)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      hk ((abs_sub _ _).trans (add_le_add hs (hp i)))).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [abs_le]
  constructor
  · obtain ⟨s, h1, h2, h3⟩ := envelope_attained' ha hR p z
    have h4 := (abs_le.mp (hsum (s := s) (by
      rw [abs_le] at hz ⊢; constructor <;> linarith))).1
    unfold lag
    rw [h3]
    unfold potential
    linarith
  · have h4 := (abs_le.mp (hsum (s := z) (by linarith))).2
    have h5 := le_envelope' (R := R) ha p (s := z) (x := z) (by linarith) le_rfl
    unfold lag
    unfold potential at h5
    linarith

end MMSE.Bounded
