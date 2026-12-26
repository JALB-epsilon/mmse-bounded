import Two.Own
import Two.Ratio

/-! The rate of the winning component in terms of the zero of the law alone, and the equality of the
ratios of the frequencies on two segments. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The rate of a mode on the segment of a zero, without the correction. -/
def clean (z z' z'' : ℝ → ℂ) (q T : ℝ) : ℝ :=
  q ^ 2 / (2 * (z T).im ^ 2) - (z' T).re ^ 2 / 2 - (z' T).im / (2 * (z T).im) -
    (z T).im * (z'' T).im / 2 * (1 / 3 - 1 / (2 * q ^ 2))

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {l l₁ l₂ : ℕ}
  {z z' z'' w w' z₁ z₁' z₁'' w₁ w₁' z₂ z₂' z₂'' w₂ w₂' : ℝ → ℂ} {C T₀ C₁ T₁ C₂ T₂ : ℝ}
  {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} {j j₁ j₂ : ℕ}

/-- The zero of the law: height, speed and acceleration, up to the variances. -/
theorem Fine.facts (h : Fine P a l z z' z'' w w' C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') (hv : Slow (spread (posHalf P) (negHalf P) a))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ T in atTop, T₀ < T ∧ 0 < spread (posHalf P) (negHalf P) a T ∧
      height l / (4 * K) ≤ (z T).im ∧ (z T).im ≤ 4 * height l / K ∧
      |(z T).re - a T| ≤ C * spread (posHalf P) (negHalf P) a T ∧ |(z' T).re| ≤ η ∧
      |(z' T).im| ≤ C * spread (posHalf P) (negHalf P) a T ∧
      ‖z'' T‖ ≤ C * spread (posHalf P) (negHalf P) a T ∧
      |(z T).im - height l / halfGap (posHalf P) (negHalf P) a T| ≤
        η * spread (posHalf P) (negHalf P) a T ∧
      |(z T).im * (z' T).im + height l ^ 2 * (spread (posHalf P) (negHalf P) a T /
        (2 * halfGap (posHalf P) (negHalf P) a T ^ 2))| ≤ η * spread (posHalf P) (negHalf P) a T := by
  have hK := hP.pos
  have hh := height_pos l
  have t := h.plain.track
  have hC := t.nonneg
  obtain ⟨S₁, hS₁, hgeo⟩ := t.geometry hP hB
  set B := 4 * height l / K with hBd
  have hB0 : 0 < B := by positivity
  set η₁ := min η (η / (2 * B)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have lim (x : ℝ) : Tendsto (fun T ↦ x * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using hv.lim.const_mul x
  have lm := (middle_lim hB).abs
  rw [abs_zero] at lm
  filter_upwards [eventually_ge_atTop S₁, hv.pos, h.height₀ η₁ hη₁0, h.height₁ (η / (2 * B)) (by positivity),
    lm.eventually (gt_mem_nhds (half_pos hη)), (lim C).eventually (gt_mem_nhds (half_pos hη)),
    (lim (height l / K)).eventually (gt_mem_nhds (show 0 < B by positivity))]
    with T i1 vT h0 h1 l1 l2 l3
  have hT := hS₁.trans_le i1
  obtain ⟨k1, k2, b1, b2, -⟩ := hgeo T i1
  have eb : half z (fun _ ↦ 0) T = (z T).im := by simp [half]
  rw [eb] at b1 b2
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  have hk0 : 0 < k := by linarith
  have b0 : 0 < (z T).im := lt_of_lt_of_le (by positivity) b1
  have s1 := t.speed T hT
  have s2 := (Complex.abs_re_le_norm _).trans s1
  have s3 := (Complex.abs_im_le_norm _).trans s1
  rw [Complex.add_re, Complex.ofReal_re] at s2
  rw [Complex.add_im, Complex.ofReal_im, add_zero] at s3
  refine ⟨hT, vT, b1, b2, ?_, ?_, s3, t.accel T hT,
    h0.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) vT.le), ?_⟩
  · have e : (z T).re - a T = (z T - (a T + (height l / k : ℝ) * Complex.I)).re := by
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
    rw [e]
    exact (Complex.abs_re_le_norm _).trans (t.near T hT)
  · have e : (z' T).re = ((z' T).re + middle (posHalf P) (negHalf P) a T) -
        middle (posHalf P) (negHalf P) a T := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  · have e : (z T).im * (z' T).im + height l ^ 2 * (v / (2 * k ^ 2)) =
        (z T).im * ((z' T).im + height l / (2 * k) * v) -
          height l / (2 * k) * v * ((z T).im - height l / k) := by
      field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos b0, abs_of_pos (by positivity : 0 < height l / (2 * k) * v)]
    have q1 : (z T).im * |(z' T).im + height l / (2 * k) * v| ≤ B * (η / (2 * B) * v) :=
      mul_le_mul b2 h1 (abs_nonneg _) hB0.le
    have q2 : height l / (2 * k) * v ≤ B := by
      refine le_trans ?_ l3.le
      refine mul_le_mul_of_nonneg_right ?_ vT.le
      exact div_le_div_of_nonneg_left hh.le hK (by linarith)
    have q3 : height l / (2 * k) * v * |(z T).im - height l / k| ≤ B * (η / (2 * B) * v) :=
      mul_le_mul q2 (h0.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) vT.le)) (abs_nonneg _) hB0.le
    have q4 : B * (η / (2 * B) * v) = η / 2 * v := by field_simp
    linarith

theorem inv_close {b β B E : ℝ} (hB : 0 < B) (h1 : B ≤ b) (h2 : B ≤ β) (h : |b - β| ≤ E) :
    |1 / b - 1 / β| ≤ E / B ^ 2 ∧ |1 / b ^ 2 - 1 / β ^ 2| ≤ 2 * E / B ^ 3 := by
  have b0 := hB.trans_le h1
  have c0 := hB.trans_le h2
  have hE := (abs_nonneg _).trans h
  have i1 : 1 / b ≤ 1 / B := one_div_le_one_div_of_le hB h1
  have i2 : 1 / β ≤ 1 / B := one_div_le_one_div_of_le hB h2
  have e1 : 1 / b - 1 / β = -(b - β) * (1 / b * (1 / β)) := by field_simp; ring
  have q1 : |1 / b - 1 / β| ≤ E / B ^ 2 := by
    rw [e1, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / b * (1 / β))]
    calc _ ≤ E * (1 / B * (1 / B)) := by gcongr
      _ = _ := by field_simp
  refine ⟨q1, ?_⟩
  have e2 : 1 / b ^ 2 - 1 / β ^ 2 = (1 / b - 1 / β) * (1 / b + 1 / β) := by field_simp; ring
  rw [e2, abs_mul, abs_of_pos (by positivity : 0 < 1 / b + 1 / β)]
  calc _ ≤ E / B ^ 2 * (1 / B + 1 / B) := by gcongr
    _ = _ := by field_simp; ring

/-- The correction changes the rate by an exponentially small amount. -/
theorem Won.rate (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) : ∃ c D, 0 < c ∧ 0 < D ∧
    ∀ᶠ T in atTop, ∃ m, HasDerivAt (fun T ↦ Real.log ‖coef (wave μ f z z' w T) j‖) m T ∧
      |m - clean z z' z'' (freq j) T| ≤
        D * (spread (posHalf P) (negHalf P) a T ^ 2 + Real.exp (-(c * T))) := by
  have hK := h.ends.pos
  have hh := height_pos l
  have hf := freq_ge h.index
  obtain ⟨c, D, hc, hD, hr⟩ := h.fine.rate h.ends h.bal h.slow h.dens h.zero h.index h.size_pos h.wins
  obtain ⟨c₁, D₁, hc₁, hD₁, hw⟩ := h.fine.corr
  obtain ⟨S₁, hS₁, hgeo⟩ := h.fine.track.geometry h.ends h.bal
  set B := height l / (4 * K) with hBd
  have hB : 0 < B := by positivity
  set q := freq j with hq
  set X := q ^ 2 * (D₁ / B ^ 3) + D₁ / B ^ 2 + D₁ with hX
  have hX0 : 0 ≤ X := by positivity
  set c₂ := min c c₁ with hc₂
  have lim : Tendsto (fun T ↦ C * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using h.slow.lim.const_mul C
  refine ⟨c₂, D + X, by positivity, by positivity, ?_⟩
  filter_upwards [hr, hw, eventually_ge_atTop S₁, h.fine.facts h.ends h.bal h.slow one_pos,
    eventually_ge_atTop 0, lim.eventually (gt_mem_nhds one_pos)]
    with T ⟨m, hm, hm'⟩ ⟨w1, _⟩ i1 ⟨_, vT, z1, _, _, _, z4, z5, _⟩ T0 l1
  refine ⟨m, hm, ?_⟩
  obtain ⟨-, -, b1, -⟩ := hgeo T i1
  set v := spread (posHalf P) (negHalf P) a T with hvd
  set E := Real.exp (-(c₁ * T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have z6 := (Complex.abs_im_le_norm _).trans z5
  have b0 : 0 < half z w T := hB.trans_le b1
  have β0 : 0 < (z T).im := hB.trans_le z1
  have hd : |half z w T - (z T).im| ≤ D₁ * E := by
    have e : half z w T - (z T).im = (w T).im := by rw [half, Complex.add_im]; ring
    rw [e]; exact (Complex.abs_im_le_norm _).trans w1
  obtain ⟨p1, p2⟩ := inv_close hB b1 z1 hd
  have p3 : |1 / 3 - 1 / (2 * q ^ 2)| ≤ 1 := by
    have : 0 < 1 / (2 * q ^ 2) := by positivity
    have h2 : 1 / (2 * q ^ 2) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le two_pos ?_
      nlinarith
    rw [abs_le]; constructor <;> linarith
  have e : heatK z w T * q ^ 2 + rate₀ z z' w T -
      half z w T * imPart z'' T / 2 * (1 / 3 - 1 / (2 * q ^ 2)) - clean z z' z'' q T =
      q ^ 2 / 2 * (1 / half z w T ^ 2 - 1 / (z T).im ^ 2) -
        (z' T).im / 2 * (1 / half z w T - 1 / (z T).im) -
        (half z w T - (z T).im) * ((z'' T).im / 2) * (1 / 3 - 1 / (2 * q ^ 2)) := by
    rw [heatK, rate₀, Two.rate, diff, clean, imPart, imPart, rePart]
    field_simp
    ring
  have t1 : |q ^ 2 / 2 * (1 / half z w T ^ 2 - 1 / (z T).im ^ 2)| ≤ q ^ 2 * (D₁ / B ^ 3) * E := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ q ^ 2 / 2 * (2 * (D₁ * E) / B ^ 3) := by gcongr
      _ = _ := by ring
  have t2 : |(z' T).im / 2 * (1 / half z w T - 1 / (z T).im)| ≤ D₁ / B ^ 2 * E := by
    rw [abs_mul, abs_div, abs_two]
    calc _ ≤ 1 * (D₁ * E / B ^ 2) := mul_le_mul (by linarith) p1 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have t3 : |(half z w T - (z T).im) * ((z'' T).im / 2) * (1 / 3 - 1 / (2 * q ^ 2))| ≤ D₁ * E := by
    rw [abs_mul, abs_mul, abs_div, abs_two]
    calc _ ≤ D₁ * E * 1 * 1 := by
          gcongr
          linarith
      _ = _ := by ring
  have x1 : Real.exp (-(c * T)) ≤ Real.exp (-(c₂ * T)) := Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_left c c₁) T0
    linarith)
  have x2 : E ≤ Real.exp (-(c₂ * T)) := Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_right c c₁) T0
    linarith)
  have x3 := mul_le_mul_of_nonneg_left x1 hD.le
  have x4 := mul_le_mul_of_nonneg_left x2 hX0
  have x5 : 0 ≤ X * v ^ 2 := by positivity
  have x6 : X * E = q ^ 2 * (D₁ / B ^ 3) * E + D₁ / B ^ 2 * E + D₁ * E := by rw [hX]; ring
  have y := abs_le.mp hm'
  have y1 := abs_le.mp t1
  have y2 := abs_le.mp t2
  have y3 := abs_le.mp t3
  have e3 : (D + X) * (v ^ 2 + Real.exp (-(c₂ * T))) = D * v ^ 2 + D * Real.exp (-(c₂ * T)) +
      X * v ^ 2 + X * Real.exp (-(c₂ * T)) := by ring
  rw [e3, abs_le]
  constructor <;> linarith [y.1, y.2, y1.1, y1.2, y2.1, y2.2, y3.1, y3.2]

/-- The rate converges. -/
theorem Fine.clean_lim (h : Fine P a l z z' z'' w w' C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') (hv : Slow (spread (posHalf P) (negHalf P) a))
    (q : ℝ) : Tendsto (clean z z' z'' q) atTop (𝓝 ((q / height l) ^ 2 * K ^ 2 / 2)) := by
  have hK := hP.pos
  have hh := height_pos l
  have gl : Tendsto (halfGap (posHalf P) (negHalf P) a) atTop (𝓝 K) := by
    have h1 := (hB.mean_right.sub hB.mean_left).div_const 2
    rw [show (K - -K) / 2 = K by ring] at h1
    exact h1
  have small {x : ℝ → ℝ} (hx : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, |x T| ≤ η) : Tendsto x atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hx (ε / 2) (half_pos hε)] with T hT
    rw [Real.dist_eq, sub_zero]; linarith
  have lv (x : ℝ) : Tendsto (fun T ↦ x * spread (posHalf P) (negHalf P) a T) atTop (𝓝 0) := by
    simpa using hv.lim.const_mul x
  have late {x : ℝ} {η : ℝ} (hη : 0 < η) : ∀ᶠ T in atTop,
      x * spread (posHalf P) (negHalf P) a T < η := (lv x).eventually (gt_mem_nhds hη)
  have l0 : Tendsto (fun T ↦ (z T).im) atTop (𝓝 (height l / K)) := by
    have h1 : Tendsto (fun T ↦ (z T).im - height l / halfGap (posHalf P) (negHalf P) a T) atTop (𝓝 0) :=
      small fun η hη ↦ by
        filter_upwards [h.facts hP hB hv one_pos, late (x := 1) hη] with T ⟨_, _, _, _, _, _, _, _, g, _⟩ g2
        linarith
    have h2 := h1.add ((tendsto_const_nhds (x := height l)).div gl hK.ne')
    simpa using h2
  have l1 : Tendsto (fun T ↦ (z' T).re) atTop (𝓝 0) := small fun η hη ↦ by
    filter_upwards [h.facts hP hB hv hη] with T ⟨_, _, _, _, _, g, _⟩ using g
  have l2 : Tendsto (fun T ↦ (z' T).im) atTop (𝓝 0) := small fun η hη ↦ by
    filter_upwards [h.facts hP hB hv one_pos, late (x := C) hη] with T ⟨_, _, _, _, _, _, g, _⟩ g2
    linarith
  have l3 : Tendsto (fun T ↦ (z'' T).im) atTop (𝓝 0) := small fun η hη ↦ by
    filter_upwards [h.facts hP hB hv one_pos, late (x := C) hη] with T ⟨_, _, _, _, _, _, _, g, _⟩ g2
    have := (Complex.abs_im_le_norm _).trans g
    linarith
  have b0 : 0 < height l / K := by positivity
  have t1 := (tendsto_const_nhds (x := q ^ 2)).div ((l0.pow 2).const_mul 2) (by positivity)
  have t2 := (l1.pow 2).div_const 2
  have t3 := l2.div (l0.const_mul 2) (by positivity)
  have t4 := (((l0.mul l3).div_const 2).mul_const (1 / 3 - 1 / (2 * q ^ 2)))
  have t := ((t1.sub t2).sub t3).sub t4
  refine t.congr' (Eventually.of_forall fun T ↦ rfl) |>.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

/-- A bounded function whose derivative converges has the limit zero for its derivative. -/
theorem slope_zero {X : ℝ → ℝ} {L B : ℝ} (hb : ∀ᶠ T in atTop, |X T| ≤ B)
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, ∃ m, HasDerivAt X m T ∧ |m - L| ≤ η) : L = 0 := by
  have pos {X : ℝ → ℝ} {L B : ℝ} (hb : ∀ᶠ T in atTop, |X T| ≤ B)
      (hd : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, ∃ m, HasDerivAt X m T ∧ |m - L| ≤ η) : ¬ 0 < L := by
    intro hL
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hb.and (hd (L / 2) (half_pos hL)))
    choose! hb' m hm hm' using hS
    have h1 := primitive_ge (Γ := X) (γ := m) (γ₀ := L / 2) (T₀ := S) (fun T hT ↦ hm T hT)
      (fun T hT ↦ by linarith [(abs_le.mp (hm' T hT)).1]) (T := S + (4 * |B| + 4) / L)
      (by have : 0 < (4 * |B| + 4) / L := by positivity
          linarith)
    have e : L / 2 * (S + (4 * |B| + 4) / L - S) = 2 * |B| + 2 := by field_simp; ring
    rw [e] at h1
    have h2 := (abs_le.mp (hb' S le_rfl)).1
    have h3 := (abs_le.mp (hb' (S + (4 * |B| + 4) / L) (by
      have : 0 < (4 * |B| + 4) / L := by positivity
      linarith))).2
    linarith [le_abs_self B]
  refine le_antisymm (not_lt.mp (pos hb hd)) ?_
  have := pos (X := fun T ↦ -X T) (L := -L) (B := B) (by simpa using hb) fun η hη ↦ by
    filter_upwards [hd η hη] with T ⟨m, hm, hm'⟩
    refine ⟨-m, hm.neg, ?_⟩
    rwa [show -m - -L = -(m - L) by ring, abs_neg]
  linarith

/-- **The ratio of the frequencies** is the same on two segments. -/
theorem Won.same_ratio (h₁ : Won P K a a' l₁ z₁ z₁' z₁'' w₁ w₁' C₁ T₁ μ f K₁ j₁)
    (h₂ : Won P K a a' l₂ z₂ z₂' z₂'' w₂ w₂' C₂ T₂ μ f K₁ j₂) :
    freq j₁ / height l₁ = freq j₂ / height l₂ := by
  have hK := h₁.ends.pos
  have hh1 := height_pos l₁
  have hh2 := height_pos l₂
  have hf1 := freq_ge h₁.index
  have hf2 := freq_ge h₂.index
  obtain ⟨B, hB⟩ := h₁.compare_bound h₂
  have lim {l j : ℕ} {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ}
      (h : Won P K a a' l z z' z'' w w' C T₀ μ f K₁ j) (η : ℝ) (hη : 0 < η) : ∀ᶠ T in atTop,
        ∃ m, HasDerivAt (fun T ↦ Real.log ‖coef (wave μ f z z' w T) j‖) m T ∧
          |m - (freq j / height l) ^ 2 * K ^ 2 / 2| ≤ η := by
    obtain ⟨c, D, hc, hD, hr⟩ := h.rate
    have lv := h.slow.lim
    have le := h.slow.exp hc one_pos
    have l1 : Tendsto (fun T ↦ D * (spread (posHalf P) (negHalf P) a T ^ 2 +
        1 * spread (posHalf P) (negHalf P) a T)) atTop (𝓝 0) := by
      simpa using ((lv.pow 2).add (lv.const_mul 1)).const_mul D
    have l2 := (h.fine.clean_lim h.ends h.bal h.slow (freq j)).sub_const
      ((freq j / height l) ^ 2 * K ^ 2 / 2)
    rw [sub_self] at l2
    have l3 := l2.abs
    rw [abs_zero] at l3
    filter_upwards [hr, le, l1.eventually (gt_mem_nhds (half_pos hη)),
      l3.eventually (gt_mem_nhds (half_pos hη))] with T ⟨m, hm, hm'⟩ g1 g2 g3
    refine ⟨m, hm, ?_⟩
    have g4 := mul_le_mul_of_nonneg_left (add_le_add_right g1 (spread (posHalf P) (negHalf P) a T ^ 2)) hD.le
    have g5 := abs_sub_le m (clean z z' z'' (freq j) T) ((freq j / height l) ^ 2 * K ^ 2 / 2)
    linarith
  have key := slope_zero (L := (freq j₁ / height l₁) ^ 2 * K ^ 2 / 2 -
    (freq j₂ / height l₂) ^ 2 * K ^ 2 / 2) hB fun η hη ↦ by
      filter_upwards [lim h₁ _ (half_pos hη), lim h₂ _ (half_pos hη)] with T ⟨m, hm, hm'⟩ ⟨n, hn, hn'⟩
      refine ⟨m - n, hm.sub hn, ?_⟩
      rw [abs_le] at hm' hn' ⊢
      constructor <;> linarith [hm'.1, hm'.2, hn'.1, hn'.2]
  have e : (freq j₁ / height l₁) ^ 2 = (freq j₂ / height l₂) ^ 2 := by
    have hK2 : 0 < K ^ 2 := by positivity
    nlinarith
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp e

end MMSE.Two
