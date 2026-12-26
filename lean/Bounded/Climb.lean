import Bounded.HitTime
import Bounded.Covering

/-! The imaginary part of a zero does not grow much during the first part of a passage. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate MeasureTheory

namespace MMSE.Bounded

/-- A set of points at which a bounded increasing function has large increments is small. -/
theorem volume_le_of_growth {S : Set ℝ} {W : ℝ → ℝ} {m M C ℓ₀ : ℝ} (hW : Monotone W)
    (hm : ∀ t, m ≤ W t) (hM : ∀ t, W t ≤ M) (hC : 0 ≤ C)
    (h : ∀ y ∈ S, ∃ ℓ, 0 < ℓ ∧ ℓ ≤ ℓ₀ ∧ ℓ ≤ C * (W y - W (y - ℓ))) :
    volume S ≤ ENNReal.ofReal (10 * C * (M - m)) := by
  choose! r hr0 hrR hrs using h
  obtain ⟨u, hut, hud, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S (fun y ↦ y) r ℓ₀ hrR 5 (by norm_num)
  have huc : u.Countable := hud.countable_of_nonempty_interior fun y hy ↦
    ⟨y, ball_subset_interior_closedBall (mem_ball_self (hr0 y (hut hy)))⟩
  have hfin (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ u) : ∑ y ∈ s, 2 * (5 * r y)
      ≤ 10 * C * (M - m) := by
    have h1 := sum_increment_le s (a := fun y ↦ y - r y) (b := fun y ↦ y + r y) hW hm hM
      (fun y hy ↦ by linarith [hr0 y (hut (hs hy))]) (fun i hi j hj hij ↦ by
        have := hud (hs hi) (hs hj) hij
        simpa only [Function.onFun, Real.closedBall_eq_Icc] using this)
    calc _ ≤ ∑ y ∈ s, 10 * C * (W (y + r y) - W (y - r y)) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have h2 := hrs y (hut (hs hy))
          have h3 := hW (by linarith [hr0 y (hut (hs hy))] : y ≤ y + r y)
          have h4 := mul_le_mul_of_nonneg_left h3 hC
          linarith
      _ = 10 * C * ∑ y ∈ s, (W (y + r y) - W (y - r y)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc volume S ≤ volume (⋃ y ∈ u, closedBall y (5 * r y)) := by
        refine measure_mono fun y hy ↦ ?_
        obtain ⟨b, hb, hyb⟩ := hucov y hy
        exact mem_iUnion₂.mpr ⟨b, hb, hyb (mem_closedBall_self (hr0 y hy).le)⟩
    _ ≤ ∑' y : u, volume (closedBall (y : ℝ) (5 * r y)) := measure_biUnion_le _ huc _
    _ ≤ _ := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        simp only [Real.volume_closedBall]
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by
          have := hr0 y (hut y.2); positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hfin (s.map (Function.Embedding.subtype _)) (by
          intro y hy
          obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          exact x.2)
        rwa [Finset.sum_map] at h

/-- First time at which a height is reached, or the final time. -/
def firstTime (Y : ℝ → ℝ) (t₁ y : ℝ) : ℝ := sInf ({s | s ∈ Icc 0 t₁ ∧ y ≤ Y s} ∪ {t₁})

section
variable {Y : ℝ → ℝ} {t₁ : ℝ}

theorem firstTime_bdd (ht₁ : 0 ≤ t₁) (y : ℝ) :
    BddBelow ({s | s ∈ Icc 0 t₁ ∧ y ≤ Y s} ∪ {t₁}) := by
  refine ⟨0, ?_⟩
  rintro s (hs | hs)
  · exact hs.1.1
  · rw [mem_singleton_iff.mp hs]; exact ht₁

theorem firstTime_le (ht₁ : 0 ≤ t₁) (y : ℝ) : firstTime Y t₁ y ≤ t₁ :=
  csInf_le (firstTime_bdd ht₁ y) (Or.inr rfl)

theorem firstTime_le_of (ht₁ : 0 ≤ t₁) {y s : ℝ} (hs : s ∈ Icc 0 t₁) (h : y ≤ Y s) :
    firstTime Y t₁ y ≤ s := csInf_le (firstTime_bdd ht₁ y) (Or.inl ⟨hs, h⟩)

theorem monotone_firstTime (ht₁ : 0 ≤ t₁) : Monotone (firstTime Y t₁) := fun y y' h ↦ by
  refine csInf_le_csInf (firstTime_bdd ht₁ y) ⟨t₁, Or.inr rfl⟩ ?_
  rintro s (hs | hs)
  · exact Or.inl ⟨hs.1, h.trans hs.2⟩
  · exact Or.inr hs

/-- The height is attained at the first time. -/
theorem firstTime_attained (ht₁ : 0 ≤ t₁) (hY : ContinuousOn Y (Icc 0 t₁)) {y : ℝ} (h0 : Y 0 ≤ y)
    (h1 : y ≤ Y t₁) : firstTime Y t₁ y ∈ Icc 0 t₁ ∧ Y (firstTime Y t₁ y) = y := by
  obtain ⟨t, ht, h2, h3⟩ := exists_first ht₁ hY h0 h1
  have hA : IsClosed ({s | s ∈ Icc 0 t₁ ∧ y ≤ Y s} ∪ {t₁}) :=
    (hY.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union isClosed_singleton
  have h4 := hA.csInf_mem ⟨t₁, Or.inr rfl⟩ (firstTime_bdd ht₁ y)
  have h5 : firstTime Y t₁ y ∈ Icc 0 t₁ ∧ y ≤ Y (firstTime Y t₁ y) := by
    rcases h4 with h | h
    · exact h
    · have : firstTime Y t₁ y = t₁ := h
      rw [this]; exact ⟨right_mem_Icc.mpr ht₁, h1⟩
  refine ⟨h5.1, le_antisymm (h3 _ ⟨h5.1.1, ?_⟩) h5.2⟩
  exact firstTime_le_of ht₁ ht h2.ge

end

/-- The clock that measures the cost of the motion. -/
def clock (Λ t : ℝ) : ℝ := t + Λ * log t

theorem clock_mono {Λ a b : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 < a) (hab : a ≤ b) : clock Λ a ≤ clock Λ b :=
  add_le_add hab (mul_le_mul_of_nonneg_left (log_le_log ha hab) hΛ)

theorem clock_growth {Λ a b : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 < a) (hab : a ≤ b) :
    (1 + Λ / b) * (b - a) ≤ clock Λ b - clock Λ a := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : 1 - a / b ≤ log b - log a := by
    have := one_sub_inv_le_log_of_pos (div_pos hb ha)
    rwa [inv_div, log_div hb.ne' ha.ne'] at this
  have h2 := mul_le_mul_of_nonneg_left h1 hΛ
  have h3 : (1 + Λ / b) * (b - a) = (b - a) + Λ * (1 - a / b) := by field_simp
  unfold clock
  rw [h3]
  linarith

/-- The heights excluded for one half. -/
theorem Half.volume_bad {k k₁ c κ A J E R N D : ℝ} {g : ℂ → ℂ → ℂ} (h : Half k c κ A J E R N g)
    (hk₁ : 0 < k₁) (hJ : 0 ≤ J) (hR : 0 < R) (hN : 1 ≤ N) (hA : 40 * (k₁ + 3) ≤ A)
    (hD : 504000 * A * (k₁ + 3) + 168 * (k₁ + 3) ^ 2 ≤ D) :
    volume (badHeights (g 0) (A * R) (k₁ + 3) (2 * R) (D * N)) ≤ ENNReal.ofReal (R / 100) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (J * R) := ⟨le_rfl, by positivity⟩
  have hA0 : 0 < A := by linarith
  have hk3 : 0 < k₁ + 3 := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h1 := h.up 0 h0
  have h2 := h.low 0 h0 (A * R / 2)
  rw [Complex.ofReal_zero] at h1 h2
  refine (volume_badHeights_le (X := A * R) (by positivity) (by linarith) hN
    (h.diff 0).differentiableOn (fun z hz hz' ↦ h1 z (by simpa using hz.le) hz'.le)
    (h2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by nlinarith) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · have : 168 * (k₁ + 3) ^ 2 ≤ D := le_trans (by nlinarith [mul_pos hA0 hk3]) hD
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have e1 : 504000 * A * (k₁ + 3) ≤ D := le_trans (by nlinarith [sq_nonneg (k₁ + 3)]) hD
    have e2 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ R * N)
    linarith

end MMSE.Bounded
