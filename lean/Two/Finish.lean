import Two.Pure
import Two.Last

/-! The contradiction: two common zeros, the difference of the laws and the law itself. A combination
of the four winning components has a derivative of the size of the square of the variances, but it is of
the size of the variances. -/

noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace MMSE.Two
open Bounded Bounded.Tilt Bounded.Tilt.Balance

/-- The coefficient of the term that does not depend on the index. -/
def side₀ (ρ : ℝ) : ℝ := (1 / ρ ^ 2 - ρ ^ 2) / 4

/-- The explicit primitive on one segment. -/
def part (ρ h : ℝ) (z z' : ℝ → ℂ) (T : ℝ) : ℝ :=
  (1 - ρ ^ 2) * (-(Real.log (z T).im) / 2 - (z T).im * (z' T).im / 6) +
    side₀ ρ * ((z T).im * (z' T).im / h ^ 2)

/-- Its derivative. -/
def partD (ρ h : ℝ) (z z' z'' : ℝ → ℂ) (T : ℝ) : ℝ :=
  (1 - ρ ^ 2) * (-((z' T).im / (z T).im) / 2 -
    ((z' T).im * (z' T).im + (z T).im * (z'' T).im) / 6) +
    side₀ ρ * (((z' T).im * (z' T).im + (z T).im * (z'' T).im) / h ^ 2)

theorem part_deriv {ρ h T : ℝ} {z z' z'' : ℝ → ℂ} (d1 : HasDerivAt z (z' T) T)
    (d2 : HasDerivAt z' (z'' T) T) (hb : 0 < (z T).im) :
    HasDerivAt (part ρ h z z') (partD ρ h z z' z'' T) T := by
  have i1 : HasDerivAt (fun T ↦ (z T).im) (z' T).im T := Flow.hasDerivAt_im d1
  have i2 : HasDerivAt (fun T ↦ (z' T).im) (z'' T).im T := Flow.hasDerivAt_im d2
  have p := i1.mul i2
  exact ((((i1.log hb.ne').neg.div_const 2).sub (p.div_const 6)).const_mul (1 - ρ ^ 2)).add
    ((p.div_const (h ^ 2)).const_mul (side₀ ρ))

/-- The two rates on one segment, combined. -/
theorem clean_split {ρ h T : ℝ} {z z' z'' : ℝ → ℂ} (hρ : 0 < ρ) (hh : 0 < h) (hb : 0 < (z T).im) :
    clean z z' z'' (ρ * h) T - ρ ^ 2 * clean z z' z'' h T - partD ρ h z z' z'' T =
      (1 - ρ ^ 2) * (-(z' T).re ^ 2 / 2 + (z' T).im ^ 2 / 6) - side₀ ρ * ((z' T).im ^ 2 / h ^ 2) := by
  rw [clean, clean, partD, side₀]
  field_simp
  ring

variable {P : Measure ℝ} [IsFiniteMeasure P] {K : ℝ} {a a' : ℝ → ℝ} {l₁ l₂ : ℕ}
  {z₁ z₁' z₁'' w₁ w₁' z₂ z₂' z₂'' w₂ w₂' : ℝ → ℂ} {C₁ T₁ C₂ T₂ : ℝ}
  {μ : Measure ℝ} {f : ℝ → ℝ} {K₁ : ℝ} {j₁ j₂ : ℕ}

/-- The combination of the four components. -/
def mix (ρ h₁ h₂ : ℝ) (z₁ z₁' z₂ z₂' : ℝ → ℂ) (X₁ X₂ Q₁ Q₂ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (X₁ T - X₂ T) - ρ ^ 2 * (Q₁ T - Q₂ T) - (part ρ h₁ z₁ z₁' T - part ρ h₂ z₂ z₂' T) +
    (1 - ρ ^ 2) * (((z₁ T).re - (z₂ T).re) * ((z₁' T).re + (z₂' T).re) / 2) -
      (1 - ρ ^ 2) * ((Real.log h₁ - Real.log h₂) / 2)

/-- The derivative of the combination is of the size of the squares. -/
theorem mix_deriv {ρ h₁ h₂ T M v δ : ℝ} {X₁ X₂ Q₁ Q₂ : ℝ → ℝ} {m₁ m₂ n₁ n₂ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (d1 : HasDerivAt z₁ (z₁' T) T) (d1' : HasDerivAt z₁' (z₁'' T) T)
    (d2 : HasDerivAt z₂ (z₂' T) T) (d2' : HasDerivAt z₂' (z₂'' T) T)
    (hb₁ : 0 < (z₁ T).im) (hb₂ : 0 < (z₂ T).im)
    (x1 : HasDerivAt X₁ m₁ T) (x2 : HasDerivAt X₂ m₂ T) (q1 : HasDerivAt Q₁ n₁ T)
    (q2 : HasDerivAt Q₂ n₂ T)
    (e1 : |m₁ - clean z₁ z₁' z₁'' (ρ * h₁) T| ≤ δ) (e2 : |m₂ - clean z₂ z₂' z₂'' (ρ * h₂) T| ≤ δ)
    (e3 : |n₁ - clean z₁ z₁' z₁'' h₁ T| ≤ δ) (e4 : |n₂ - clean z₂ z₂' z₂'' h₂ T| ≤ δ)
    (hv : 0 ≤ v) (hM : 0 ≤ M) (s1 : |(z₁' T).im| ≤ M * v) (s2 : |(z₂' T).im| ≤ M * v)
    (s3 : |(z₁ T).re - (z₂ T).re| ≤ M * v) (s4 : |(z₁'' T).re| ≤ M * v) (s5 : |(z₂'' T).re| ≤ M * v) :
    ∃ m, HasDerivAt (mix ρ h₁ h₂ z₁ z₁' z₂ z₂' X₁ X₂ Q₁ Q₂) m T ∧
      |m| ≤ (2 * M ^ 2 + |side₀ ρ| * (M ^ 2 / h₁ ^ 2 + M ^ 2 / h₂ ^ 2)) * v ^ 2 + 4 * δ := by
  have r1 : HasDerivAt (fun T ↦ (z₁ T).re) (z₁' T).re T := Flow.hasDerivAt_re d1
  have r2 : HasDerivAt (fun T ↦ (z₂ T).re) (z₂' T).re T := Flow.hasDerivAt_re d2
  have r3 : HasDerivAt (fun T ↦ (z₁' T).re) (z₁'' T).re T := Flow.hasDerivAt_re d1'
  have r4 : HasDerivAt (fun T ↦ (z₂' T).re) (z₂'' T).re T := Flow.hasDerivAt_re d2'
  have dc := (((r1.sub r2).mul (r3.add r4)).div_const 2).const_mul (1 - ρ ^ 2)
  have dm := ((((x1.sub x2).sub ((q1.sub q2).const_mul (ρ ^ 2))).sub
    ((part_deriv (ρ := ρ) (h := h₁) d1 d1' hb₁).sub (part_deriv (ρ := ρ) (h := h₂) d2 d2' hb₂))).add
      dc).sub_const ((1 - ρ ^ 2) * ((Real.log h₁ - Real.log h₂) / 2))
  refine ⟨_, dm, ?_⟩
  have c1 := clean_split (z := z₁) (z' := z₁') (z'' := z₁'') hρ hh₁ hb₁
  have c2 := clean_split (z := z₂) (z' := z₂') (z'' := z₂'') hρ hh₂ hb₂
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hρ3 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have hMv : 0 ≤ M * v := by positivity
  set A := (z₁ T).re - (z₂ T).re with hA
  have sq (x : ℝ) (hx : |x| ≤ M * v) : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ M ^ 2 * v ^ 2 := by
    refine ⟨sq_nonneg x, ?_⟩
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  obtain ⟨b1, b1'⟩ := sq _ s1
  obtain ⟨b2, b2'⟩ := sq _ s2
  have p1 : |(1 - ρ ^ 2) * ((z₁' T).im ^ 2 / 6 - (z₂' T).im ^ 2 / 6 +
      A * ((z₁'' T).re + (z₂'' T).re) / 2)| ≤ 2 * (M ^ 2 * v ^ 2) := by
    rw [abs_mul, abs_of_pos hρ2]
    refine (mul_le_of_le_one_left (abs_nonneg _) hρ3).trans ?_
    have t1 : |A * ((z₁'' T).re + (z₂'' T).re) / 2| ≤ M ^ 2 * v ^ 2 := by
      rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul s3 ((abs_add_le _ _).trans (add_le_add s4 s5)) (abs_nonneg _) hMv
      calc _ ≤ M * v * (M * v + M * v) / 2 := by gcongr
        _ = _ := by ring
    have t2 := abs_le.mp t1
    rw [abs_le]
    constructor <;> linarith [t2.1, t2.2]
  have p2 : |side₀ ρ * ((z₁' T).im ^ 2 / h₁ ^ 2 - (z₂' T).im ^ 2 / h₂ ^ 2)| ≤
      |side₀ ρ| * (M ^ 2 / h₁ ^ 2 + M ^ 2 / h₂ ^ 2) * v ^ 2 := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc _ ≤ M ^ 2 * v ^ 2 / h₁ ^ 2 + M ^ 2 * v ^ 2 / h₂ ^ 2 := by gcongr
      _ = _ := by ring
  have hρ4 : ρ ^ 2 ≤ 1 := by linarith
  have p3 (x : ℝ) (hx : |x| ≤ δ) : |ρ ^ 2 * x| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ4).trans hx
  have e3' := abs_le.mp (p3 _ e3)
  have e4' := abs_le.mp (p3 _ e4)
  rw [abs_le] at e1 e2 p1 p2 ⊢
  simp only [Pi.sub_apply, Pi.add_apply] at *
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3'.1, e3'.2, e4'.1, e4'.2, p1.1, p1.2, p2.1, p2.2]

/-- The combination is of the size of the variances, with an explicit coefficient. -/
theorem mix_size {ρ h₁ h₂ T M K v k η : ℝ} {X₁ X₂ Q₁ Q₂ : ℝ → ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hK : 0 < K) (hv : 0 < v) (hη : 0 < η) (hM : 0 ≤ M) (hk : 0 < k)
    (hk2 : k ≤ 2 * K) (l1 : η * v ≤ h₁ / (4 * K)) (l2 : η * v ≤ h₂ / (4 * K))
    (x : |X₁ T - X₂ T| ≤ η * v) (q : |Q₁ T - Q₂ T| ≤ η * v)
    (g1 : |(z₁ T).im - h₁ / k| ≤ η * v) (g2 : |(z₂ T).im - h₂ / k| ≤ η * v)
    (p1 : |(z₁ T).im * (z₁' T).im + h₁ ^ 2 * (v / (2 * k ^ 2))| ≤ η * v)
    (p2 : |(z₂ T).im * (z₂' T).im + h₂ ^ 2 * (v / (2 * k ^ 2))| ≤ η * v)
    (s1 : |(z₁ T).re - (z₂ T).re| ≤ M * v) (s2 : |(z₁' T).re| ≤ η) (s3 : |(z₂' T).re| ≤ η) :
    |mix ρ h₁ h₂ z₁ z₁' z₂ z₂' X₁ X₂ Q₁ Q₂ T +
      (1 - ρ ^ 2) / 6 * (h₁ ^ 2 - h₂ ^ 2) * (v / (2 * k ^ 2))| ≤
      (3 + 4 * K / h₁ + 4 * K / h₂ + |side₀ ρ| * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) + M) * (η * v) := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hρ3 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have hρ4 : ρ ^ 2 ≤ 1 := by linarith
  have h0 : 0 < η * v := by positivity
  set U := v / (2 * k ^ 2) with hU
  -- the logarithms
  have lg {h b : ℝ} (hh : 0 < h) (hl : η * v ≤ h / (4 * K)) (hg : |b - h / k| ≤ η * v) :
      |Real.log b - (Real.log h - Real.log k)| ≤ 4 * K / h * (η * v) := by
    have r1 : h / (2 * K) ≤ h / k := div_le_div_of_nonneg_left hh.le hk hk2
    have r2 := (log_sub_le (r := h / (2 * K)) (by positivity) r1 hg
      (by calc _ ≤ _ := hl
            _ = _ := by ring)).2
    rw [Real.log_div hh.ne' hk.ne'] at r2
    calc _ ≤ _ := r2
      _ = _ := by field_simp; ring
  have g1' := lg hh₁ l1 g1
  have g2' := lg hh₂ l2 g2
  have t1 : |ρ ^ 2 * (Q₁ T - Q₂ T)| ≤ η * v := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ4).trans q
  have t2 : |(1 - ρ ^ 2) * (((Real.log (z₁ T).im - (Real.log h₁ - Real.log k)) -
      (Real.log (z₂ T).im - (Real.log h₂ - Real.log k))) / 2 +
        (((z₁ T).im * (z₁' T).im + h₁ ^ 2 * U) - ((z₂ T).im * (z₂' T).im + h₂ ^ 2 * U)) / 6 +
          ((z₁ T).re - (z₂ T).re) * ((z₁' T).re + (z₂' T).re) / 2)| ≤
        4 * K / h₁ * (η * v) + 4 * K / h₂ * (η * v) + η * v + M * (η * v) := by
    rw [abs_mul, abs_of_pos hρ2]
    refine (mul_le_of_le_one_left (abs_nonneg _) hρ3).trans ?_
    have c : |((z₁ T).re - (z₂ T).re) * ((z₁' T).re + (z₂' T).re) / 2| ≤ M * (η * v) := by
      rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul s1 ((abs_add_le _ _).trans (add_le_add s2 s3)) (abs_nonneg _) (by positivity)
      calc _ ≤ M * v * (η + η) / 2 := by gcongr
        _ = _ := by ring
    have n1 : 0 ≤ 4 * K / h₁ * (η * v) := by positivity
    have n2 : 0 ≤ 4 * K / h₂ * (η * v) := by positivity
    rw [abs_le] at c g1' g2' p1 p2 ⊢
    constructor <;> linarith [c.1, c.2, g1'.1, g1'.2, g2'.1, g2'.2, p1.1, p1.2, p2.1, p2.2]
  have t3 : |side₀ ρ * (((z₁ T).im * (z₁' T).im + h₁ ^ 2 * U) / h₁ ^ 2 -
      ((z₂ T).im * (z₂' T).im + h₂ ^ 2 * U) / h₂ ^ 2)| ≤
        |side₀ ρ| * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) * (η * v) := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < h₁ ^ 2), abs_of_pos (by positivity : 0 < h₂ ^ 2)]
    calc _ ≤ η * v / h₁ ^ 2 + η * v / h₂ ^ 2 := by gcongr
      _ = _ := by ring
  have e : mix ρ h₁ h₂ z₁ z₁' z₂ z₂' X₁ X₂ Q₁ Q₂ T + (1 - ρ ^ 2) / 6 * (h₁ ^ 2 - h₂ ^ 2) * U =
      (X₁ T - X₂ T) - ρ ^ 2 * (Q₁ T - Q₂ T) +
      (1 - ρ ^ 2) * (((Real.log (z₁ T).im - (Real.log h₁ - Real.log k)) -
      (Real.log (z₂ T).im - (Real.log h₂ - Real.log k))) / 2 +
        (((z₁ T).im * (z₁' T).im + h₁ ^ 2 * U) - ((z₂ T).im * (z₂' T).im + h₂ ^ 2 * U)) / 6 +
          ((z₁ T).re - (z₂ T).re) * ((z₁' T).re + (z₂' T).re) / 2) -
      side₀ ρ * (((z₁ T).im * (z₁' T).im + h₁ ^ 2 * U) / h₁ ^ 2 -
      ((z₂ T).im * (z₂' T).im + h₂ ^ 2 * U) / h₂ ^ 2) := by
    rw [mix, part, part]
    field_simp
    ring
  rw [e]
  rw [abs_le] at x t1 t2 t3 ⊢
  constructor <;> linarith [x.1, x.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

set_option maxHeartbeats 2000000 in
/-- **The contradiction** for two common zeros with modes of the same parity. -/
theorem finish (h₁ : Won P K a a' l₁ z₁ z₁' z₁'' w₁ w₁' C₁ T₁ μ f K₁ j₁)
    (h₂ : Won P K a a' l₂ z₂ z₂' z₂'' w₂ w₂' C₂ T₂ μ f K₁ j₂)
    (g₁ : Won P K a a' l₁ z₁ z₁' z₁'' (fun _ ↦ 0) (fun _ ↦ 0) C₁ T₁ P one K (2 * l₁ + 1))
    (g₂ : Won P K a a' l₂ z₂ z₂' z₂'' (fun _ ↦ 0) (fun _ ↦ 0) C₂ T₂ P one K (2 * l₂ + 1))
    (hl : l₁ ≠ l₂) (hj : j₁ % 2 = j₂ % 2) (hlt : j₁ < 2 * l₁ + 1) : False := by
  have hK := h₁.ends.pos
  have hh1 := height_pos l₁
  have hh2 := height_pos l₂
  have hf1 := freq_ge h₁.index
  have hv := h₁.slow
  have c1 := h₁.fine.track.nonneg
  have c2 := h₂.fine.track.nonneg
  have hr := h₁.same_ratio h₂
  set ρ := freq j₁ / height l₁ with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρd, div_lt_one hh1, ← freq_height, freq, freq]
    have h1 : (j₁ : ℝ) < ((2 * l₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    have := Real.pi_pos
    gcongr
  have q1 : freq j₁ = ρ * height l₁ := by rw [hρd]; field_simp
  have q2 : freq j₂ = ρ * height l₂ := by rw [hr]; field_simp
  have hne : height l₁ ^ 2 - height l₂ ^ 2 ≠ 0 := by
    intro h
    have h1 : height l₁ = height l₂ :=
      (pow_left_inj₀ hh1.le hh2.le two_ne_zero).mp (by linarith)
    rw [height, height] at h1
    have h2 := mul_right_cancel₀ Real.pi_pos.ne' h1
    exact hl (by exact_mod_cast add_right_cancel h2)
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  set v := spread (posHalf P) (negHalf P) a with hvd
  set k := halfGap (posHalf P) (negHalf P) a with hkd
  set κ := (1 - ρ ^ 2) / 6 * (height l₁ ^ 2 - height l₂ ^ 2) with hκ
  have hκ0 : 0 < |κ| := abs_pos.mpr (mul_ne_zero (by positivity) hne)
  set M := C₁ + C₂ with hM
  have hM0 : 0 ≤ M := by positivity
  set Y := mix ρ (height l₁) (height l₂) z₁ z₁' z₂ z₂'
    (fun T ↦ Real.log ‖coef (wave μ f z₁ z₁' w₁ T) j₁‖)
    (fun T ↦ Real.log ‖coef (wave μ f z₂ z₂' w₂ T) j₂‖)
    (fun T ↦ Real.log ‖coef (wave P one z₁ z₁' (fun _ ↦ 0) T) (2 * l₁ + 1)‖)
    (fun T ↦ Real.log ‖coef (wave P one z₂ z₂' (fun _ ↦ 0) T) (2 * l₂ + 1)‖) with hY
  have one' (l : ℕ) : freq (2 * l + 1) / height l = 1 := by
    rw [freq_height, div_self (height_pos l).ne']
  have lim (x : ℝ) : Tendsto (fun T ↦ x * v T) atTop (𝓝 0) := by simpa using hv.lim.const_mul x
  -- the size of the combination
  set W := 3 + 4 * K / height l₁ + 4 * K / height l₂ +
    |side₀ ρ| * (1 / height l₁ ^ 2 + 1 / height l₂ ^ 2) + M with hW
  have hW0 : 0 < W := by positivity
  have size : ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, 0 < v T ∧ K / 2 ≤ k T ∧ k T ≤ 2 * K ∧
      |Y T + κ * (v T / (2 * k T ^ 2))| ≤ η * v T := fun η hη ↦ by
    have hη' : 0 < η / W := by positivity
    filter_upwards [h₁.compare_same h₂ hr hj hη', g₁.compare_same g₂ (by rw [one', one']) (by omega) hη',
      h₁.fine.facts h₁.ends h₁.bal hv hη', h₂.fine.facts h₁.ends h₁.bal hv hη', h₁.geo one_pos,
      (lim (η / W)).eventually (gt_mem_nhds (show 0 < height l₁ / (4 * K) by positivity)),
      (lim (η / W)).eventually (gt_mem_nhds (show 0 < height l₂ / (4 * K) by positivity))]
      with T x q ⟨_, vT, _, _, a1, b1, _, _, d1, e1⟩ ⟨_, _, _, _, a2, b2, _, _, d2, e2⟩
        ⟨_, _, k1, k2, _⟩ l1 l2
    refine ⟨vT, k1, k2, ?_⟩
    have s1 : |(z₁ T).re - (z₂ T).re| ≤ M * v T := by
      have e : (z₁ T).re - (z₂ T).re = ((z₁ T).re - a T) - ((z₂ T).re - a T) := by ring
      rw [e, hM, add_mul]
      exact (abs_sub _ _).trans (add_le_add a1 a2)
    have key := mix_size (X₁ := fun T ↦ Real.log ‖coef (wave μ f z₁ z₁' w₁ T) j₁‖)
      (X₂ := fun T ↦ Real.log ‖coef (wave μ f z₂ z₂' w₂ T) j₂‖)
      (Q₁ := fun T ↦ Real.log ‖coef (wave P one z₁ z₁' (fun _ ↦ 0) T) (2 * l₁ + 1)‖)
      (Q₂ := fun T ↦ Real.log ‖coef (wave P one z₂ z₂' (fun _ ↦ 0) T) (2 * l₂ + 1)‖)
      hρ hρ1 hh1 hh2 hK vT hη' hM0 (by linarith : 0 < k T) k2 l1.le l2.le x q d1 d2 e1 e2 s1 b1 b2
    refine key.trans (le_of_eq ?_)
    rw [← hW]
    field_simp
    rfl
  -- the lower bound and the limit
  have low : ∀ᶠ T in atTop, |κ| / (16 * K ^ 2) * v T ≤ |Y T| := by
    filter_upwards [size (|κ| / (16 * K ^ 2)) (by positivity)] with T ⟨vT, k1, k2, h⟩
    have hk0 : 0 < k T := by linarith
    have u1 : v T / (8 * K ^ 2) ≤ v T / (2 * k T ^ 2) := by
      refine div_le_div_of_nonneg_left vT.le (by positivity) ?_
      nlinarith
    have u2 : |κ * (v T / (2 * k T ^ 2))| = |κ| * (v T / (2 * k T ^ 2)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < v T / (2 * k T ^ 2))]
    have u3 := mul_le_mul_of_nonneg_left u1 hκ0.le
    have u4 : |κ| * (v T / (8 * K ^ 2)) = 2 * (|κ| / (16 * K ^ 2) * v T) := by ring
    have u5 := abs_sub (Y T + κ * (v T / (2 * k T ^ 2))) (Y T)
    rw [add_sub_cancel_left, u2] at u5
    linarith
  have lY : Tendsto Y atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (lim (|κ| * (2 / K ^ 2) + 1))
    filter_upwards [size 1 one_pos] with T ⟨vT, k1, k2, h⟩
    have hk0 : 0 < k T := by linarith
    have u1 : v T / (2 * k T ^ 2) ≤ 2 / K ^ 2 * v T := by
      rw [div_mul_eq_mul_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : K ^ 2 ≤ 4 * k T ^ 2 := by nlinarith
      nlinarith
    have u2 : |κ * (v T / (2 * k T ^ 2))| ≤ |κ| * (2 / K ^ 2 * v T) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < v T / (2 * k T ^ 2))]
      exact mul_le_mul_of_nonneg_left u1 hκ0.le
    have u3 := abs_sub (Y T + κ * (v T / (2 * k T ^ 2))) (κ * (v T / (2 * k T ^ 2)))
    rw [add_sub_cancel_right] at u3
    rw [Real.norm_eq_abs]
    linarith
  -- the derivative
  obtain ⟨r1, D1, hr1, hD1, x1⟩ := h₁.rate
  obtain ⟨r2, D2, hr2, hD2, x2⟩ := h₂.rate
  obtain ⟨r3, D3, hr3, hD3, x3⟩ := g₁.rate
  obtain ⟨r4, D4, hr4, hD4, x4⟩ := g₂.rate
  set r := min (min r1 r2) (min r3 r4) with hrd
  have hr0 : 0 < r := by positivity
  set D := D1 + D2 + D3 + D4 with hD
  have hD0 : 0 < D := by positivity
  set G := 2 * M ^ 2 + |side₀ ρ| * (M ^ 2 / height l₁ ^ 2 + M ^ 2 / height l₂ ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  have der : ∀ᶠ T in atTop, ∃ m, HasDerivAt Y m T ∧
      |m| ≤ (G + 4 * D) * (v T ^ 2 + Real.exp (-(r * T))) := by
    filter_upwards [x1, x2, x3, x4, h₁.fine.facts h₁.ends h₁.bal hv one_pos,
      h₂.fine.facts h₁.ends h₁.bal hv one_pos, eventually_ge_atTop 0]
      with T ⟨m₁, y1, y1'⟩ ⟨m₂, y2, y2'⟩ ⟨n₁, y3, y3'⟩ ⟨n₂, y4, y4'⟩
        ⟨t1, vT, b1, _, a1, _, s1, u1, _⟩ ⟨t2, _, b2, _, a2, _, s2, u2, _⟩ T0
    have up {ri Di : ℝ} (h1 : r ≤ ri) (h2 : 0 < Di) (h3 : Di ≤ D) :
        Di * (v T ^ 2 + Real.exp (-(ri * T))) ≤ D * (v T ^ 2 + Real.exp (-(r * T))) := by
      have e1 : Real.exp (-(ri * T)) ≤ Real.exp (-(r * T)) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h1 T0])
      gcongr
    have z1 := y1'.trans (up ((min_le_left _ _).trans (min_le_left _ _)) hD1 (by linarith))
    have z2 := y2'.trans (up ((min_le_left _ _).trans (min_le_right _ _)) hD2 (by linarith))
    have z3 := y3'.trans (up ((min_le_right _ _).trans (min_le_left _ _)) hD3 (by linarith))
    have z4 := y4'.trans (up ((min_le_right _ _).trans (min_le_right _ _)) hD4 (by linarith))
    rw [q1] at z1
    rw [q2] at z2
    rw [freq_height] at z3 z4
    have m1 : C₁ * v T ≤ M * v T := mul_le_mul_of_nonneg_right (by linarith) vT.le
    have m2 : C₂ * v T ≤ M * v T := mul_le_mul_of_nonneg_right (by linarith) vT.le
    have s3 : |(z₁ T).re - (z₂ T).re| ≤ M * v T := by
      have e : (z₁ T).re - (z₂ T).re = ((z₁ T).re - a T) - ((z₂ T).re - a T) := by ring
      rw [e, hM, add_mul]
      exact (abs_sub _ _).trans (add_le_add a1 a2)
    obtain ⟨m, hm, hm'⟩ := mix_deriv hρ hρ1 hh1 hh2 (h₁.fine.track.dz T t1) (h₁.fine.track.dz' T t1)
      (h₂.fine.track.dz T t2) (h₂.fine.track.dz' T t2) (lt_of_lt_of_le (by positivity) b1)
      (lt_of_lt_of_le (by positivity) b2) y1 y2 y3 y4 z1 z2 z3 z4 vT.le hM0 (s1.trans m1) (s2.trans m2)
      s3 (((Complex.abs_re_le_norm _).trans u1).trans m1) (((Complex.abs_re_le_norm _).trans u2).trans m2)
    refine ⟨m, hm, hm'.trans ?_⟩
    have p1 : 0 ≤ G * Real.exp (-(r * T)) := by positivity
    linarith
  exact no_tail hv h₁.fine.track.sum hr0 (by positivity : 0 < G + 4 * D)
    (by positivity : 0 < |κ| / (16 * K ^ 2)) der lY low

end MMSE.Two
