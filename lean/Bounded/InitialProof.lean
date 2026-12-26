import Bounded.InitialBound

/-! Proof of `initial` for every continuous zero of the solution. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded.Tilt

variable {p n : Measure ℝ} [IsFiniteMeasure p] [NeZero p] [IsFiniteMeasure n] [NeZero n]
  {K b : ℝ} {a a' : ℝ → ℝ}

namespace Balance

/-- A zero in the moving frame, compared with its distance to the balance point. -/
theorem frame_gap (h : Balance p n K b a a') {S t η d : ℝ} (hS : b < S)
    (hη : ∀ T, S ≤ T → |a' T| ≤ η) (hd : |d| ≤ η) (ht : 0 ≤ t) (w : ℂ) :
    |(w - ((a S - d * t : ℝ) : ℂ)).re - (w.re - a (S + t))| ≤ 2 * η * t := by
  have h1 := h.shift_le hS hη ht
  have h2 : |d * t| ≤ η * t := by
    rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_right hd ht
  rw [Complex.sub_re, Complex.ofReal_re]
  calc _ = |(a (S + t) - a S) + d * t| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem initial (h : Balance p n K b a a') {z : ℝ → ℂ} {T₀ J : ℝ} (hz : ContinuousOn z (Ici T₀))
    (hz0 : ∀ T, T₀ ≤ T → whole p n T (z T) = 0) (hJ : 0 < J) : ∃ L : ℝ, 0 ≤ L ∧
    ∃ ε > 0, ∃ ρ₀ T₁, ∀ ρ S s : ℝ, ρ₀ ≤ ρ → T₁ ≤ S → 0 ≤ s → s ≤ J * ρ →
      (1 / ρ + startCost (spread p n a) L ρ S) * (log ρ * log (log ρ)) < ε → gap z a S ≤ ρ →
      (∀ t ∈ Icc S (S + s), gap z a t ≤ 2 * ρ) → gap z a (S + s) ≤ 9 / 5 * ρ := by
  have hK := h.pos
  set A := 40 * (2 * K + 3) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨C, R₀, hC, hR₀, hstart⟩ := start_bound (k₀ := K / 2) (k₁ := 2 * K) (c := K / 8)
    (κ := K / 2) (A := A) (J := J / 2) (E := 2 * K + 6 * K ^ 2 * (J / 2)) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) le_rfl
  set L := (4 * A + 6 * J * K) / K with hL
  have hL0 : 0 < L := by positivity
  set D := cost K (K / 8) with hD
  have hD1 : 1 ≤ D := one_le_cost hK.le (by positivity)
  set η := min (K / 8) (1 / (80 * J)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hηK : η ≤ K / 8 := min_le_left _ _
  have hηJ : η * J ≤ 1 / 80 := by
    have : η ≤ 1 / (80 * J) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨T₁, hT₁, hlate⟩ := h.late hη0
  refine ⟨L, hL0.le, 1 / (2 * C * D), by positivity, max (exp 2) (max (2 / L) R₀), max T₁ T₀,
    fun ρ S s hρ hS hs hsJ hX hq0 hq ↦ ?_⟩
  have hρ1 : exp 2 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2 : 2 / L ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρ3 : R₀ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := (exp_pos 2).trans_le hρ1
  have hLρ : 2 ≤ L * ρ := by rwa [div_le_iff₀ hL0, mul_comm] at hρ2
  have hS1 : T₁ ≤ S := (le_max_left _ _).trans hS
  have hS0 : T₀ ≤ S := (le_max_right _ _).trans hS
  have hSb : b < S := hT₁.trans_le hS1
  have hlS (T : ℝ) (hT : S ≤ T) := hlate T (hS1.trans hT)
  obtain ⟨hg, hG⟩ := h.halves hJ hA0.le hSb (fun T hT ↦ ⟨(hlS T hT).1.trans hηK,
    (hlS T hT).2.1.trans hηK, (hlS T hT).2.2.trans hηK⟩) hρ0 hL hLρ
  obtain ⟨-, m1, m2⟩ := hlS (S + L * ρ) (by linarith)
  have hwhole (t : ℝ) (u : ℂ) := h.whole_eq (L := L * ρ) hSb t u
  -- the frame
  generalize hm : mean p a (S + L * ρ) = m at hg hG m1 hwhole
  generalize hm' : mean n a (S + L * ρ) = m' at hg hG m2 hwhole
  have b1 := abs_le.mp m1
  have b2 := abs_le.mp m2
  have hd : |(m + m') / 2| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  set Z : ℝ → ℂ := fun t ↦ z (S + t) - ((a S - (m + m') / 2 * t : ℝ) : ℂ) with hZ
  have hZre (t : ℝ) (ht : t ∈ Icc 0 s) : |(Z t).re - ((z (S + t)).re - a (S + t))| ≤ ρ / 40 := by
    refine (h.frame_gap hSb (fun T hT ↦ (hlS T hT).1) hd ht.1 _).trans ?_
    calc 2 * η * t ≤ 2 * η * (J * ρ) :=
          mul_le_mul_of_nonneg_left (ht.2.trans hsJ) (by positivity)
      _ = 2 * (η * J) * ρ := by ring
      _ ≤ _ := by nlinarith
  have hZim (t : ℝ) : (Z t).im = (z (S + t)).im := by
    simp only [hZ, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hgap (t : ℝ) (ht : t ∈ Icc 0 s) {B : ℝ} (hB : gap z a (S + t) ≤ B) :
      |(Z t).re| ≤ B + ρ / 40 ∧ |(Z t).im| ≤ B := by
    obtain ⟨g1, g2⟩ := max_le_iff.mp hB
    refine ⟨?_, by rwa [hZim]⟩
    calc _ = |((Z t).re - ((z (S + t)).re - a (S + t))) + ((z (S + t)).re - a (S + t))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith [hZre t ht])
  have hcont : ContinuousOn Z (Icc 0 s) := by
    refine ContinuousOn.sub (hz.comp (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
    simp only [mem_Ici]; linarith [ht.1]
  have hzero (t : ℝ) (ht : t ∈ Icc 0 s) :
      both ((m - m') / 2) (cfactor (lawAt p a S) 1 ((m - m') / 2) m)
        (cfactor (lawAt (n.map Neg.neg) (fun T ↦ -a T) S) 1 ((m - m') / 2)
          (mean (n.map Neg.neg) (fun T ↦ -a T) (S + L * ρ))) t (Z t) = 0 := by
    obtain ⟨c, hc, he⟩ := hwhole t (Z t)
    rw [hZ, add_sub_cancel, hz0 (S + t) (by linarith [ht.1])] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  have hX0 : 0 ≤ 1 / ρ + startCost (spread p n a) L ρ S := by
    refine add_nonneg (by positivity) (integral_nonneg fun t ↦ mul_nonneg ?_ (h.spread_nonneg t))
    split_ifs with ht
    · exact div_nonneg (by linarith [ht.1]) hρ0.le
    · exact le_rfl
  have hN1 : 1 ≤ D * (ρ * (1 / ρ + startCost (spread p n a) L ρ S)) := by
    refine one_le_mul_of_one_le_of_one_le hD1 ?_
    have h1 : 0 ≤ startCost (spread p n a) L ρ S := by
      refine integral_nonneg fun t ↦ mul_nonneg ?_ (h.spread_nonneg t)
      split_ifs with ht
      · exact div_nonneg (by linarith [ht.1]) hρ0.le
      · exact le_rfl
    rw [mul_add, mul_one_div_cancel hρ0.ne']
    linarith [mul_nonneg hρ0.le h1]
  have hsmall := cost_small (D := D) (by linarith) (by linarith) hρ1 hX0 hX
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hend := hstart ((m - m') / 2) (2 * ρ) _ _ _ Z s (by linarith) (by linarith) hg hG
    (by linarith) hN1 hsmall hs (by linarith) hcont hzero (fun t ht ↦ by
      obtain ⟨g1, g2⟩ := hgap t ht (hq (S + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ⟨by linarith, by linarith⟩)
    (by linarith [(hgap 0 h0 (B := ρ) (by rwa [add_zero])).1])
    (by linarith [(hgap 0 h0 (B := ρ) (by rwa [add_zero])).2])
  have hs' : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  refine max_le ?_ (by rw [← hZim]; linarith [hend.2])
  calc _ = |(Z s).re - ((Z s).re - ((z (S + s)).re - a (S + s)))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith [hZre s hs', hend.1])

end Balance

end MMSE.Bounded.Tilt
