import Bounded.Heights

/-! The set of bad heights is short. -/

noncomputable section
open MeasureTheory Set Real

namespace MMSE.Bounded

variable {g : ℂ → ℂ} {X B M : ℝ}

/-- Disjoint closed balls on the line have distant centers. -/
theorem lt_abs_of_disjoint {a b r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : Disjoint (Metric.closedBall a r) (Metric.closedBall b s)) : r + s < |a - b| := by
  by_contra hc
  have hrs : 0 < r + s := by linarith
  have h1 : |b - a| / (r + s) ≤ 1 := by
    rw [abs_sub_comm, div_le_one hrs]; exact not_lt.mp hc
  refine Set.not_disjoint_iff.mpr ⟨a + (b - a) * (r / (r + s)), ?_, ?_⟩ h
  · rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_pos (div_pos hr hrs)]
    calc _ = |b - a| / (r + s) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  · rw [Metric.mem_closedBall, Real.dist_eq,
      show a + (b - a) * (r / (r + s)) - b = -((b - a) * (s / (r + s))) by field_simp; ring,
      abs_neg, abs_mul, abs_of_pos (div_pos hs hrs)]
    calc _ = |b - a| / (r + s) * s := by ring
      _ ≤ 1 * s := by gcongr
      _ = s := one_mul s

/-- Heights at which `g` is very small on a whole disc of some scale. -/
def badHeights (g : ℂ → ℂ) (X B R L : ℝ) : Set ℝ :=
  {y | |y| ≤ X / 20 ∧ ∃ r, 0 < r ∧ r ≤ R ∧
    ∀ z, dist z (diskCenter B r y) < r / 4 → ‖g z‖ < exp (-L)}

/-- The bad heights have length at most a constant times `M / L`. -/
theorem volume_badHeights_le (hX : 0 < X) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hg : DifferentiableOn ℂ g {z | 0 < z.re ∧ z.re < X})
    (hup : ∀ z : ℂ, 0 < z.re → z.re < X → ‖g z‖ ≤ exp M)
    (hlow : exp (-M) ≤ ‖g ((X / 2 : ℝ) : ℂ)‖) {R L : ℝ} (hR : B * R ≤ X / 20)
    (hL : 168 * B ^ 2 ≤ L) :
    volume (badHeights g X B R L) ≤ ENNReal.ofReal (5040 * X * B * M / L) := by
  have hB0 : 0 < B := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  choose! r hr0 hrR hrs using fun y (hy : y ∈ badHeights g X B R L) ↦ hy.2
  obtain ⟨u, hut, hud, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (badHeights g X B R L) (fun y ↦ y) r R hrR 5 (by norm_num)
  have huc : u.Countable := hud.countable_of_nonempty_interior fun y hy ↦
    ⟨y, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hr0 y (hut hy)))⟩
  -- the total of the scales in a finite part
  have hfin (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ u) : ∑ y ∈ s, 2 * (5 * r y)
      ≤ 5040 * X * B * M / L := by
    set n := ⌊L / (168 * B ^ 2)⌋₊ with hn
    have h1 : 1 ≤ L / (168 * B ^ 2) := (one_le_div (by positivity)).mpr hL
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_floor_iff _).mpr h1
    have hn2 : L / (168 * B ^ 2) ≤ 2 * n := by linarith [Nat.lt_floor_add_one (L / (168 * B ^ 2))]
    have hn3 : n * (168 * B ^ 2) ≤ L := by
      rw [← le_div_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have hbad (y : ℝ) (hy : y ∈ s) : y ∈ badHeights g X B R L := hut (hs hy)
    have key := sum_scales_le hX hB hM hg hup hlow s (y := fun y ↦ y) (r := r)
      (fun y hy ↦ hr0 y (hbad y hy))
      (fun y hy ↦ (mul_le_mul_of_nonneg_left (hrR y (hbad y hy)) hB0.le).trans hR)
      (fun y hy ↦ (hbad y hy).1)
      (fun i hi j hj hij ↦ lt_abs_of_disjoint (hr0 i (hbad i hi)) (hr0 j (hbad j hj))
        (hud (hs hi) (hs hj) hij)) hn3
      (fun y hy z hz ↦ (hrs y (hbad y hy) z (by
        rw [hz]; linarith [hr0 y (hbad y hy)])).le)
    rw [← Finset.mul_sum] at key
    set T := ∑ y ∈ s, r y with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun y hy ↦ (hr0 y (hbad y hy)).le
    have h2 : L ≤ 336 * B ^ 2 * n := by
      rw [div_le_iff₀ (by positivity)] at hn2; linarith
    have h3 : L * T ≤ 504 * X * B * M := by
      calc L * T ≤ 336 * B ^ 2 * n * T := mul_le_mul_of_nonneg_right h2 hT0
        _ = 336 * B * (n * (B * T)) := by ring
        _ ≤ 336 * B * (3 / 2 * M * X) := mul_le_mul_of_nonneg_left key (by positivity)
        _ = _ := by ring
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hT, le_div_iff₀ hL0]
    linarith
  calc volume (badHeights g X B R L)
      ≤ volume (⋃ y ∈ u, Metric.closedBall y (5 * r y)) := by
        refine measure_mono fun y hy ↦ ?_
        obtain ⟨b, hb, hyb⟩ := hucov y hy
        exact mem_iUnion₂.mpr ⟨b, hb, hyb (Metric.mem_closedBall_self (hr0 y hy).le)⟩
    _ ≤ ∑' y : u, volume (Metric.closedBall (y : ℝ) (5 * r y)) := measure_biUnion_le _ huc _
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

end MMSE.Bounded
