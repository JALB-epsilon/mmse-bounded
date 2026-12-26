import Two.Comp
import Two.Slower

/-! The last step on the real line: a function whose derivative is of the size of the square of the
variances cannot be of the size of the variances. -/

noncomputable section
open Set Filter Topology

namespace MMSE.Two

/-- There are late times after which a slow function is never larger. -/
theorem Slow.late_max {v : ℝ → ℝ} (h : Slow v) (S : ℝ) :
    ∃ T, S ≤ T ∧ 0 < v T ∧ ∀ s, T ≤ s → v s ≤ v T := by
  obtain ⟨S₁, h1⟩ := eventually_atTop.mp (h.pos.and (h.slow 1 one_pos))
  set A := max S S₁ with hA
  have pA := (h1 A (le_max_right _ _)).1
  obtain ⟨S₂, h2⟩ := eventually_atTop.mp (h.lim.eventually (gt_mem_nhds pA))
  have hc : ContinuousOn v (Icc A (max A S₂)) := fun s hs ↦
    (h1 s ((le_max_right _ _).trans hs.1)).2.1.continuousAt.continuousWithinAt
  obtain ⟨T, hT, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨A, left_mem_Icc.mpr (le_max_left _ _)⟩ hc
  have hAT : v A ≤ v T := hmax (left_mem_Icc.mpr (le_max_left _ _))
  refine ⟨T, (le_max_left _ _).trans hT.1, pA.trans_le hAT, fun s hs ↦ ?_⟩
  rcases le_total s (max A S₂) with h3 | h3
  · exact hmax ⟨hT.1.trans hs, h3⟩
  · exact (h2 s ((le_max_right _ _).trans h3)).le.trans hAT

/-- **No function of the size of the variances** has a derivative of the size of their square. -/
theorem no_tail {v Y : ℝ → ℝ} (h : Slow v) {T₀ c D δ : ℝ} (hs : Summed v T₀) (hc : 0 < c) (hD : 0 < D)
    (hδ : 0 < δ) (hY : ∀ᶠ T in atTop, ∃ m, HasDerivAt Y m T ∧
      |m| ≤ D * (v T ^ 2 + Real.exp (-(c * T)))) (hl : Tendsto Y atTop (𝓝 0))
    (hb : ∀ᶠ T in atTop, δ * v T ≤ |Y T|) : False := by
  obtain ⟨E, B, hE⟩ := hs
  obtain ⟨S₁, h1⟩ := eventually_atTop.mp ((hY.and hb).and
    ((h.exp hc (show 0 < δ * c / (4 * D) by positivity)).and (h.pos.and (eventually_gt_atTop T₀))))
  -- the primitive of the variances is close to its supremum
  have hbdd : BddAbove (E '' Ici S₁) :=
    ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact (le_abs_self _).trans (hE s (h1 s hs).2.2.2).2⟩
  have mono : MonotoneOn E (Ici S₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s hs ↦ (hE s (h1 s hs).2.2.2).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs
      exact (hE s (h1 s hs.le).2.2.2).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hE s (h1 s hs.le).2.2.2).1.deriv]
      exact (h1 s hs.le).2.2.1.le
  set L := sSup (E '' Ici S₁) with hL
  obtain ⟨_, ⟨S₂, hS₂, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (⟨E S₁, S₁, self_mem_Ici, rfl⟩ :
    (E '' Ici S₁).Nonempty) (show L - δ / (4 * D) < L by linarith [show 0 < δ / (4 * D) by positivity])
  obtain ⟨T, hT, vT, hmax⟩ := h.late_max S₂
  have hST : S₁ ≤ T := le_trans hS₂ hT
  have hET : L - δ / (4 * D) < E T := h2.trans_le (mono hS₂ hST hT)
  obtain ⟨⟨-, low⟩, hexp, -⟩ := h1 T hST
  -- both signs
  have side {σ : ℝ} (hσ : |σ| = 1) : -(σ * Y T) ≤ δ / 2 * v T := by
    let Z : ℝ → ℝ := fun s ↦ σ * Y s - D * v T * E s + D / c * Real.exp (-(c * s))
    have hZ : AntitoneOn Z (Ici T) := by
      have dZ (s : ℝ) (hs : T ≤ s) : ∃ m, HasDerivAt Z m s ∧ m ≤ 0 := by
        obtain ⟨⟨⟨m, hm, hm'⟩, -⟩, -, vs, hs0⟩ := h1 s (hST.trans hs)
        have d1 : HasDerivAt (fun s ↦ Real.exp (-(c * s))) (Real.exp (-(c * s)) * -(c * 1)) s :=
          (((hasDerivAt_id s).const_mul c).neg).exp
        refine ⟨_, ((hm.const_mul σ).sub ((hE s hs0).1.const_mul (D * v T))).add
          (d1.const_mul (D / c)), ?_⟩
        have e1 : D / c * (Real.exp (-(c * s)) * -(c * 1)) = -(D * Real.exp (-(c * s))) := by
          field_simp
        have e2 : σ * m ≤ D * (v s ^ 2 + Real.exp (-(c * s))) := by
          refine (le_abs_self _).trans ?_
          rwa [abs_mul, hσ, one_mul]
        have e3 : D * v s ^ 2 ≤ D * v T * v s := by
          rw [mul_assoc, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmax s hs) vs.le) hD.le
        rw [e1]
        linarith
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨m, hm, -⟩ := dZ s hs
        exact hm.continuousAt.continuousWithinAt
      · rw [interior_Ici] at hs
        obtain ⟨m, hm, -⟩ := dZ s hs.le
        exact hm.differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        obtain ⟨m, hm, hm'⟩ := dZ s hs.le
        rw [hm.deriv]; exact hm'
    have bound : ∀ᶠ s in atTop, -(σ * Y T) - δ / 2 * v T ≤ -(σ * Y s) := by
      filter_upwards [eventually_ge_atTop T] with s hs
      have q1 : Z s ≤ Z T := hZ self_mem_Ici hs hs
      have q2 : E s ≤ L := le_csSup hbdd ⟨s, hST.trans hs, rfl⟩
      have q3 : D * v T * (E s - E T) ≤ δ / 4 * v T := by
        calc _ ≤ D * v T * (δ / (4 * D)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by field_simp
      have q4 : D / c * Real.exp (-(c * T)) ≤ δ / 4 * v T := by
        calc _ ≤ D / c * (δ * c / (4 * D) * v T) := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = _ := by field_simp
      have q5 : 0 ≤ D / c * Real.exp (-(c * s)) := by positivity
      simp only [Z] at q1
      linarith
    have lim : Tendsto (fun s ↦ -(σ * Y s)) atTop (𝓝 0) := by simpa using (hl.const_mul σ).neg
    have := ge_of_tendsto lim bound
    linarith
  have s1 := side (σ := 1) abs_one
  have s2 := side (σ := -1) (by rw [abs_neg, abs_one])
  have s3 : |Y T| ≤ δ / 2 * v T := abs_le.mpr ⟨by linarith, by linarith⟩
  have s4 : 0 < δ * v T := by positivity
  linarith

end MMSE.Two
