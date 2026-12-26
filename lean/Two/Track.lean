import Two.Size
import Two.Segment

/-! The segment between a zero and its conjugate, for any density whose transform vanishes near a
zero of a law. The transform on the segment is a flow with small coefficients. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- A zero `z` of a law with index `l`, and a small correction `w`. The function `g` bounds the
variances and the velocity of the correction. -/
structure Track (P : Measure ℝ) (a : ℝ → ℝ) (l : ℕ) (z z' z'' w w' : ℝ → ℂ) (g : ℝ → ℝ) (C T₀ : ℝ) :
    Prop where
  nonneg : 0 ≤ C
  one : 1 ≤ T₀
  dz : ∀ T, T₀ < T → HasDerivAt z (z' T) T
  dz' : ∀ T, T₀ < T → HasDerivAt z' (z'' T) T
  dw : ∀ T, T₀ < T → HasDerivAt w (w' T) T
  cz' : ContinuousOn z' (Ioi T₀)
  cz'' : ContinuousOn z'' (Ioi T₀)
  cw' : ContinuousOn w' (Ioi T₀)
  near : ∀ T, T₀ < T → ‖z T - (a T + (height l / halfGap (posHalf P) (negHalf P) a T : ℝ) *
    Complex.I)‖ ≤ C * g T
  speed : ∀ T, T₀ < T → ‖z' T + middle (posHalf P) (negHalf P) a T‖ ≤ C * g T
  accel : ∀ T, T₀ < T → ‖z'' T‖ ≤ C * g T
  im : ∀ T, T₀ < T → |(w T).im| ≤ C * g T
  vel : ∀ T, T₀ < T → ‖w' T‖ ≤ C * g T
  bound : ∀ T, T₀ < T → 0 ≤ g T
  sum : Summed g T₀
  lim : Tendsto g atTop (𝓝 0)
  small : Tendsto w atTop (𝓝 0)

section defs
variable (μ : Measure ℝ) (f : ℝ → ℝ) (z z' z'' w w' : ℝ → ℂ)

def mid (T : ℝ) : ℝ := (z T + w T).re
def half (T : ℝ) : ℝ := (z T + w T).im
def mid' (T : ℝ) : ℝ := (z' T + w' T).re
def half' (T : ℝ) : ℝ := (z' T + w' T).im
def rePart (z : ℝ → ℂ) (T : ℝ) : ℝ := (z T).re
def imPart (z : ℝ → ℂ) (T : ℝ) : ℝ := (z T).im

/-- The transform on the segment. -/
def wave (T x : ℝ) : ℂ := seg μ f (mid z w) (half z w) (imPart z') (rePart z') T x

/-- The three coefficients of the flow and the bound of its potential. -/
def heatK (T : ℝ) : ℝ := diff (half z w) T
def rate₀ (T : ℝ) : ℝ := rate (half z w) (imPart z') (rePart z') T
def lag₁ (T : ℝ) : ℝ := lag (imPart z') (half' z' w') (half z w) T
def lag₂ (T : ℝ) : ℝ := lag (rePart z') (mid' z' w') (half z w) T
def pot₀ (T : ℝ) : ℝ := potBound (mid' z' w') (half z w) (half' z' w') (imPart z') (imPart z'')
  (rePart z') (rePart z'') T
end defs

theorem height_pos (l : ℕ) : 0 < height l := by
  rw [height]; push_cast; positivity

theorem freq_height (l : ℕ) : freq (2 * l + 1) = height l := by
  rw [freq, height]; push_cast; ring

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' g : ℝ → ℝ} {l : ℕ}
  {z z' z'' w w' : ℝ → ℂ} {C T₀ : ℝ}

theorem abs_middle_le (hP : Ends P K) (h : Balance (posHalf P) (negHalf P) K 0 a a') (T : ℝ) :
    |middle (posHalf P) (negHalf P) a T| ≤ K := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have m1 := abs_le.mp (abs_mean_le h.abs_right a T)
  have m2 := abs_le.mp (abs_mean_le h.abs_left a T)
  rw [middle, abs_le]
  constructor <;> linarith

/-- Uniform bounds for the geometry of the segment. -/
theorem Track.geometry (h : Track P a l z z' z'' w w' g C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') : ∃ T₁, T₀ < T₁ ∧ ∀ T, T₁ ≤ T →
      K / 2 ≤ halfGap (posHalf P) (negHalf P) a T ∧ halfGap (posHalf P) (negHalf P) a T ≤ 2 * K ∧
      height l / (4 * K) ≤ half z w T ∧ half z w T ≤ 4 * height l / K ∧
      |half z w T - height l / halfGap (posHalf P) (negHalf P) a T| ≤ 2 * C * g T ∧ C * g T ≤ 1 ∧
      ‖w T‖ ≤ 1 := by
  have := hP.halves.neZero_right
  have := hP.halves.neZero_left
  have hK := hB.pos
  have hh := height_pos l
  obtain ⟨S₁, hS₁, hl⟩ := hB.late (η := K / 8) (by positivity)
  have e1 : ∀ᶠ T in atTop, 2 * C * g T < min (height l / (4 * K)) 1 := by
    have := h.lim.const_mul (2 * C)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ T in atTop, ‖w T‖ < 1 := by
    have := h.small.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨max (T₀ + 1) (max S₁ S₂), lt_max_of_lt_left (lt_add_one T₀), fun T hT ↦ ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨i1, i2, i3⟩ := hT
  obtain ⟨g1, g2⟩ := hS₂ T i3
  have hT0 : T₀ < T := by linarith
  obtain ⟨-, l2, l3⟩ := hl T i2
  have l2 := abs_le.mp l2
  have l3 := abs_le.mp l3
  have k1 : K / 2 ≤ halfGap (posHalf P) (negHalf P) a T := by rw [halfGap]; linarith
  have k2 : halfGap (posHalf P) (negHalf P) a T ≤ 2 * K := by rw [halfGap]; linarith
  set k := halfGap (posHalf P) (negHalf P) a T with hk
  have hk0 : 0 < k := by linarith
  have hCg : 0 ≤ C * g T := mul_nonneg h.nonneg (h.bound T hT0)
  have d1 : |half z w T - height l / k| ≤ 2 * C * g T := by
    have h1 := (Complex.abs_im_le_norm _).trans (h.near T hT0)
    have e : (z T - (a T + (height l / k : ℝ) * Complex.I)).im = (z T).im - height l / k := by simp
    rw [e] at h1
    have h2 := h.im T hT0
    have e3 : half z w T - height l / k = ((z T).im - height l / k) + (w T).im := by
      rw [half, Complex.add_im]; ring
    rw [e3]
    exact (abs_add_le _ _).trans (by linarith)
  have d2 := abs_le.mp d1
  have m1 := g1.le.trans (min_le_left _ _)
  have m2 := g1.le.trans (min_le_right _ _)
  have b1 : height l / (2 * K) ≤ height l / k := div_le_div_of_nonneg_left hh.le hk0 k2
  have b2 : height l / k ≤ 2 * height l / K := by
    rw [div_le_div_iff₀ hk0 hK]; nlinarith
  have b3 : height l / (2 * K) = 2 * (height l / (4 * K)) := by field_simp; norm_num
  have b4 : height l / (4 * K) ≤ 2 * height l / K := by
    rw [div_le_div_iff₀ (by positivity) hK]; nlinarith [mul_pos hh hK]
  have b5 : 4 * height l / K = 2 * (2 * height l / K) := by ring
  exact ⟨k1, k2, by linarith, by linarith, d1, by linarith, g2.le⟩

omit [IsFiniteMeasure P] in
/-- **The flow on the segment.** -/
theorem Track.flow (h : Track P a l z z' z'' w w' g C T₀) {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ}
    (hf : Dens μ f K₁) (h0 : ∀ T, T₀ < T → tr μ f T (z T + w T) = 0) {T₁ : ℝ} (hT₁ : T₀ < T₁)
    (hg : ∀ T, T₁ ≤ T → 0 < half z w T) : ∃ V' Vx Vxx p : ℝ → ℝ → ℂ,
      Flow (wave μ f z z' w) V' Vx Vxx p (heatK z w) (rate₀ z z' w) (lag₁ z z' w w') (lag₂ z z' w w')
        (pot₀ z z' z'' w w') T₁ := by
  have re {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
      HasDerivAt (fun T ↦ (f T).re) f'.re T := Flow.hasDerivAt_re hf
  have im {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
      HasDerivAt (fun T ↦ (f T).im) f'.im T := Flow.hasDerivAt_im hf
  have sub : Ioi T₁ ⊆ Ioi T₀ := Ioi_subset_Ioi hT₁.le
  have cre {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi T₀)) : ContinuousOn (fun T ↦ (f T).re) (Ioi T₁) :=
    Complex.continuous_re.comp_continuousOn (hf.mono sub)
  have cim {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi T₀)) : ContinuousOn (fun T ↦ (f T).im) (Ioi T₁) :=
    Complex.continuous_im.comp_continuousOn (hf.mono sub)
  have hs : Seg (mid z w) (mid' z' w') (half z w) (half' z' w') (imPart z') (imPart z'') (rePart z')
      (rePart z'') T₁ :=
    ⟨fun T hT ↦ hg T hT.le, fun T hT ↦ re ((h.dz T (hT₁.trans hT)).add (h.dw T (hT₁.trans hT))),
      fun T hT ↦ im ((h.dz T (hT₁.trans hT)).add (h.dw T (hT₁.trans hT))),
      fun T hT ↦ im (h.dz' T (hT₁.trans hT)), fun T hT ↦ re (h.dz' T (hT₁.trans hT)),
      cre (h.cz'.add h.cw'), cim (h.cz'.add h.cw'), cim h.cz'', cre h.cz''⟩
  have e1 (T : ℝ) : (mid z w T : ℂ) + half z w T * Complex.I = z T + w T := Complex.re_add_im _
  have e2 (T : ℝ) : (mid z w T : ℂ) - half z w T * Complex.I = conj (z T + w T) := by
    rw [← e1, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring
  exact ⟨_, _, _, _, seg_flow hs hf (fun T hT ↦ by rw [e1]; exact h0 T (hT₁.trans hT))
    (fun T hT ↦ by rw [e2, tr_conj, h0 T (hT₁.trans hT), map_zero])⟩

set_option maxHeartbeats 1000000 in
/-- **The coefficients are small.** -/
theorem Track.coefs (h : Track P a l z z' z'' w w' g C T₀) (hP : Ends P K)
    (hB : Balance (posHalf P) (negHalf P) K 0 a a') : ∃ C₁ T₁, 0 ≤ C₁ ∧ T₀ < T₁ ∧
      (∀ T, T₁ ≤ T → K ^ 2 / (32 * height l ^ 2) ≤ heatK z w T ∧ |imPart z' T| ≤ C₁ * g T ∧
        |rePart z' T| ≤ K + 1 ∧ |lag₁ z z' w w' T| ≤ C₁ * g T ∧ |lag₂ z z' w w' T| ≤ C₁ * g T ∧
        |pot₀ z z' z'' w w' T| ≤ C₁ * g T) ∧
      ∀ j : ℕ, ∃ C₂, 0 ≤ C₂ ∧ ∀ T, T₁ ≤ T → |heatK z w T * freq j ^ 2 + rate₀ z z' w T -
        ((freq j / height l) ^ 2 * halfGap (posHalf P) (negHalf P) a T ^ 2 -
          middle (posHalf P) (negHalf P) a T ^ 2) / 2| ≤ C₂ * g T := by
  have hK := hB.pos
  have hh := height_pos l
  have hC := h.nonneg
  obtain ⟨T₁, hT₁, hgeo⟩ := h.geometry hP hB
  set H := height l with hH
  set B := 4 * H / K with hBd
  have hB0 : 0 < B := by positivity
  set D := 4 * K / H with hD
  have hD0 : 0 < D := by positivity
  set C₁ := C + D * C + (B * (2 * C) + 4 * C * (K + 2)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have basic (T : ℝ) (hT : T₁ ≤ T) : 0 < half z w T ∧ 1 / half z w T ≤ D ∧ |imPart z' T| ≤ C * g T ∧
      |rePart z' T + middle (posHalf P) (negHalf P) a T| ≤ C * g T := by
    obtain ⟨-, -, b1, -, -, -, -⟩ := hgeo T hT
    have hT0 := hT₁.trans_le hT
    have b0 : 0 < half z w T := lt_of_lt_of_le (by positivity) b1
    have s1 := h.speed T hT0
    refine ⟨b0, ?_, ?_, ?_⟩
    · rw [hD, div_le_div_iff₀ b0 hh]
      rw [div_le_iff₀ (by positivity)] at b1
      linarith
    · have := (Complex.abs_im_le_norm _).trans s1
      simpa [imPart] using this
    · have := (Complex.abs_re_le_norm _).trans s1
      simpa [rePart] using this
  refine ⟨C₁, T₁, hC₁0, hT₁, fun T hT ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨-, -, b1, b2, -, b4, -⟩ := hgeo T hT
    obtain ⟨b0, i1, i2, i3⟩ := basic T hT
    have hT0 := hT₁.trans_le hT
    have hg0 := h.bound T hT0
    have hCg : 0 ≤ C * g T := mul_nonneg hC hg0
    have v1 := h.vel T hT0
    have a1 := h.accel T hT0
    have x1 := (Complex.abs_im_le_norm _).trans v1
    have x2 := (Complex.abs_re_le_norm _).trans v1
    have y1 : |imPart z'' T| ≤ C * g T := (Complex.abs_im_le_norm _).trans a1
    have y2 : |rePart z'' T| ≤ C * g T := (Complex.abs_re_le_norm _).trans a1
    have e : |rePart z' T| ≤ K + 1 := by
      have m := abs_middle_le hP hB T
      have : rePart z' T = (rePart z' T + middle (posHalf P) (negHalf P) a T) -
        middle (posHalf P) (negHalf P) a T := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith)
    have q1 : lag₁ z z' w w' T = (w' T).im * (1 / half z w T) := by
      rw [lag₁, lag, half', imPart, Complex.add_im]; ring
    have q2 : lag₂ z z' w w' T = (w' T).re * (1 / half z w T) := by
      rw [lag₂, lag, mid', rePart, Complex.add_re]; ring
    have r0 : 0 ≤ 1 / half z w T := by positivity
    have q1' : |lag₁ z z' w w' T| ≤ D * C * g T := by
      rw [q1, abs_mul, abs_of_nonneg r0]
      calc _ ≤ C * g T * D := by gcongr
        _ = _ := by ring
    have q2' : |lag₂ z z' w w' T| ≤ D * C * g T := by
      rw [q2, abs_mul, abs_of_nonneg r0]
      calc _ ≤ C * g T * D := by gcongr
        _ = _ := by ring
    have t1 : 0 ≤ (B * (2 * C) + 4 * C * (K + 2)) * g T := by positivity
    have t2 : 0 ≤ D * C * g T := by positivity
    have t3 : C₁ * g T = C * g T + D * C * g T + (B * (2 * C) + 4 * C * (K + 2)) * g T := by
      rw [hC₁]; ring
    refine ⟨?_, by linarith, e, by linarith, by linarith, ?_⟩
    · rw [heatK, diff, div_le_div_iff₀ (by positivity) (by positivity)]
      have : half z w T ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ b0.le b2 2
      have e2 : K ^ 2 * B ^ 2 = 16 * H ^ 2 := by rw [hBd]; field_simp; norm_num
      nlinarith [sq_nonneg K]
    · have p1 : half z w T * |lag₁ z z' w w' T| ≤ C * g T := by
        rw [q1, abs_mul, abs_of_nonneg r0]
        have : half z w T * (|(w' T).im| * (1 / half z w T)) = |(w' T).im| := by field_simp
        rw [this]; exact x1
      have p2 : half z w T * |lag₂ z z' w w' T| ≤ C * g T := by
        rw [q2, abs_mul, abs_of_nonneg r0]
        have : half z w T * (|(w' T).re| * (1 / half z w T)) = |(w' T).re| := by field_simp
        rw [this]; exact x2
      have e3 : pot₀ z z' z'' w w' T = half z w T * (|imPart z'' T| + |rePart z'' T|) +
          2 * (half z w T * |lag₁ z z' w w' T| + half z w T * |lag₂ z z' w w' T|) *
            (|imPart z' T| + |rePart z' T|) := by
        rw [pot₀, potBound, lag₁, lag₂]; ring
      have p3 : half z w T * (|imPart z'' T| + |rePart z'' T|) ≤ B * (C * g T + C * g T) := by gcongr
      have p4 : 2 * (half z w T * |lag₁ z z' w w' T| + half z w T * |lag₂ z z' w w' T|) *
          (|imPart z' T| + |rePart z' T|) ≤ 2 * (C * g T + C * g T) * (1 + (K + 1)) := by
        gcongr
        linarith
      have p5 : 0 ≤ pot₀ z z' z'' w w' T := by rw [e3]; positivity
      rw [abs_of_nonneg p5, e3, t3]
      nlinarith
  · set F := freq j ^ 2 with hF
    have hF0 : 0 ≤ F := sq_nonneg _
    refine ⟨F * D ^ 2 / H ^ 2 * (2 * K * C) * (H + 2 * K * B) + C * (2 * K + 1) + D * C, by positivity,
      fun T hT ↦ ?_⟩
    obtain ⟨k1, k2, b1, b2, b3, b4, -⟩ := hgeo T hT
    obtain ⟨b0, i1, i2, i3⟩ := basic T hT
    have hT0 := hT₁.trans_le hT
    have hg0 := h.bound T hT0
    set k := halfGap (posHalf P) (negHalf P) a T with hk
    set d := middle (posHalf P) (negHalf P) a T with hd
    set b := half z w T with hbd
    set e := rePart z' T with he
    set c := imPart z' T with hc
    have hk0 : 0 < k := by linarith
    have hm : |d| ≤ K := abs_middle_le hP hB T
    have e1 : heatK z w T * F + rate₀ z z' w T - ((freq j / H) ^ 2 * k ^ 2 - d ^ 2) / 2 =
        F / 2 * (1 / b) ^ 2 / H ^ 2 * ((H - b * k) * (H + b * k)) - (e + d) * (e - d) / 2 -
          c * (1 / b) / 2 := by
      rw [heatK, rate₀, rate, diff, hF]
      change 1 / (2 * b ^ 2) * freq j ^ 2 + (-(e ^ 2) / 2 - 1 / (2 * b ^ 2) * (b * c)) - _ = _
      field_simp
      ring
    have x1 : |H - b * k| ≤ 2 * K * (2 * C * g T) := by
      have : H - b * k = -((b - H / k) * k) := by field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hk0, mul_comm]
      exact mul_le_mul k2 b3 (abs_nonneg _) (by positivity)
    have x2 : |H + b * k| ≤ H + 2 * K * B := by
      rw [abs_of_pos (by positivity)]
      have := mul_le_mul b2 k2 hk0.le hB0.le
      linarith
    have r0 : 0 ≤ 1 / b := by positivity
    have x3 : |F / 2 * (1 / b) ^ 2 / H ^ 2 * ((H - b * k) * (H + b * k))| ≤
        F / 2 * D ^ 2 / H ^ 2 * (2 * K * (2 * C * g T) * (H + 2 * K * B)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ F / 2 * (1 / b) ^ 2 / H ^ 2)]
      gcongr
    have x4 : |(e + d) * (e - d) / 2| ≤ C * g T * (2 * K + 1) / 2 := by
      have : |e - d| ≤ 2 * K + 1 := by
        have e5 : e - d = (e + d) - 2 * d := by ring
        rw [e5]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]
        linarith
      rw [abs_div, abs_mul, abs_two]
      gcongr
    have x5 : |c * (1 / b) / 2| ≤ C * g T * D / 2 := by
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg r0]
      gcongr
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add x3 x4)) x5).trans ?_)
    have y1 : 0 ≤ C * g T * (2 * K + 1) := by positivity
    have y2 : 0 ≤ C * g T * D := by positivity
    have y3 : F / 2 * D ^ 2 / H ^ 2 * (2 * K * (2 * C * g T) * (H + 2 * K * B)) =
        F * D ^ 2 / H ^ 2 * (2 * K * C) * (H + 2 * K * B) * g T := by ring
    rw [y3]
    nlinarith

end MMSE.Two
