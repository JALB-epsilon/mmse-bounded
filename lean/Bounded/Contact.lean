import Motion.Envelope
import Mathlib.Analysis.Calculus.MeanValue

/-! Points near a place force the lag of the running maximum to grow there. -/

noncomputable section
open Real MMSE.Motion

namespace MMSE.Bounded

variable {ι : Type*} [Fintype ι] {a R : ℝ}

/-- Distance from the point `x` down to the running maximum of the potential. -/
def lag (a R : ℝ) (p : ι → ℝ) (x : ℝ) : ℝ := x - envelope a R p x

theorem monotone_kernel (ha : 0 < a) : Monotone (kernel a) :=
  monotone_of_hasDerivAt_nonneg (kernel_deriv ha) fun z ↦ (weight_pos ha z).le

theorem potential_step (ha : 0 < a) (p : ι → ℝ) {x y : ℝ} (h : x ≤ y) :
    potential a p y ≤ potential a p x + (y - x) := by
  have : ∑ i, kernel a (x - p i) ≤ ∑ i, kernel a (y - p i) :=
    Finset.sum_le_sum fun i _ ↦ monotone_kernel ha (by linarith)
  unfold potential
  linarith

theorem le_envelope' (ha : 0 < a) (p : ι → ℝ) {s x : ℝ} (h1 : x - R ≤ s) (h2 : s ≤ x) :
    potential a p s ≤ envelope a R p x := by
  have h := le_envelope (R := R) ha (u := s - x) ⟨by linarith, by linarith⟩ p x
  rwa [add_sub_cancel] at h

theorem envelope_attained' (ha : 0 < a) (hR : 0 < R) (p : ι → ℝ) (x : ℝ) :
    ∃ s, x - R ≤ s ∧ s ≤ x ∧ envelope a R p x = potential a p s := by
  obtain ⟨u, hu, h⟩ := envelope_attained ha hR p x
  exact ⟨x + u, by linarith [hu.1], by linarith [hu.2], h⟩

/-- The lag does not decrease from left to right. -/
theorem monotone_lag (ha : 0 < a) (hR : 0 < R) (p : ι → ℝ) : Monotone (lag a R p) := by
  intro x y hxy
  obtain ⟨s, h1, h2, h3⟩ := envelope_attained' ha hR p y
  unfold lag
  rw [h3]
  rcases le_total s x with h | h
  · have := le_envelope' (R := R) ha p (s := s) (x := x) (by linarith) h
    linarith
  · have h4 := potential_step ha p h
    have h5 := le_envelope' (R := R) ha p (s := x) (x := x) (by linarith) le_rfl
    linarith

/-- If the maximum for `y` lies to the left of `x`, the lag grows by the whole length. -/
private theorem lag_jump (ha : 0 < a) (p : ι → ℝ) {x y s : ℝ} (hxy : x ≤ y)
    (h1 : y - R ≤ s) (h2 : s ≤ x) (h3 : envelope a R p y = potential a p s) :
    lag a R p x + (y - x) ≤ lag a R p y := by
  have := le_envelope' (R := R) ha p (s := s) (x := x) (by linarith) h2
  unfold lag
  rw [h3]
  linarith

theorem kernel_increment (ha : 0 < a) {Q b c : ℝ} (hcb : c ≤ b) (hb : |b| ≤ Q) (hc : |c| ≤ Q) :
    2 * a / (a + Q) * (b - c) ≤ kernel a b - kernel a c := by
  refine (convex_Icc c b).mul_sub_le_image_sub_of_le_deriv
    (continuous_kernel ha).continuousOn
    (fun x _ ↦ (kernel_deriv ha x).differentiableAt.differentiableWithinAt) ?_
    c ⟨le_rfl, hcb⟩ b ⟨hcb, le_rfl⟩ hcb
  intro x hx
  rw [interior_Icc] at hx
  rw [(kernel_deriv ha x).deriv]
  have hx' : |x| ≤ Q := by
    rw [abs_le] at hb hc ⊢
    constructor <;> linarith [hx.1, hx.2]
  unfold weight
  gcongr

/-- Contribution of one point at `q` to the growth of the lag about `x₀`. -/
def push (a r x₀ q : ℝ) : ℝ :=
  if |q - x₀| ≤ r then 4 * a * log (1 + r / a) else 8 * a * r / (a + 5 * |q - x₀|)

theorem push_le (ha : 0 < a) {r x₀ q s₁ s₂ : ℝ} (hr : 0 < r)
    (h1 : x₀ - 4 * r ≤ s₁) (h1' : s₁ ≤ x₀ - 2 * r) (h2 : x₀ + 2 * r ≤ s₂)
    (h2' : s₂ ≤ x₀ + 4 * r) :
    push a r x₀ q ≤ kernel a (s₂ - q) - kernel a (s₁ - q) := by
  unfold push
  split_ifs with h
  · rw [abs_le] at h
    have e1 : kernel a r ≤ kernel a (s₂ - q) := monotone_kernel ha (by linarith)
    have e2 : kernel a (s₁ - q) ≤ kernel a (-r) := monotone_kernel ha (by linarith)
    rw [kernel_neg] at e2
    rw [kernel_pos_eq ha hr.le] at e1 e2
    linarith
  · have h' : r < |q - x₀| := not_le.mp h
    have b1 : |s₂ - q| ≤ 5 * |q - x₀| := by
      calc |s₂ - q| = |(s₂ - x₀) - (q - x₀)| := by congr 1; ring
        _ ≤ |s₂ - x₀| + |q - x₀| := abs_sub _ _
        _ ≤ 4 * r + |q - x₀| := by
            gcongr; rw [abs_le]; constructor <;> linarith
        _ ≤ _ := by linarith
    have b2 : |s₁ - q| ≤ 5 * |q - x₀| := by
      calc |s₁ - q| = |(s₁ - x₀) - (q - x₀)| := by congr 1; ring
        _ ≤ |s₁ - x₀| + |q - x₀| := abs_sub _ _
        _ ≤ 4 * r + |q - x₀| := by
            gcongr; rw [abs_le]; constructor <;> linarith
        _ ≤ _ := by linarith
    refine le_trans ?_ (kernel_increment ha (by linarith) b1 b2)
    calc 8 * a * r / (a + 5 * |q - x₀|) = 2 * a / (a + 5 * |q - x₀|) * (4 * r) := by ring
      _ ≤ _ := by gcongr; linarith

/-- Growth of the lag across an interval, bounded below by the points near it. -/
theorem lag_spread (ha : 0 < a) (hR : 0 < R) (p : ι → ℝ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    min (2 * r) (∑ i, push a r x₀ (p i))
      ≤ lag a R p (x₀ + 4 * r) - lag a R p (x₀ - 4 * r) := by
  obtain ⟨s₂, h1, h2, h3⟩ := envelope_attained' ha hR p (x₀ + 4 * r)
  obtain ⟨s₁, g1, g2, g3⟩ := envelope_attained' ha hR p (x₀ - 2 * r)
  have mono := monotone_lag ha hR p
  rcases lt_or_ge s₂ (x₀ + 2 * r) with h | h
  · have e := lag_jump ha p (x := x₀ + 2 * r) (by linarith) h1 h.le h3
    have := mono (show x₀ - 4 * r ≤ x₀ + 2 * r by linarith)
    exact (min_le_left _ _).trans (by linarith)
  rcases lt_or_ge s₁ (x₀ - 4 * r) with g | g
  · have e := lag_jump ha p (x := x₀ - 4 * r) (by linarith) g1 g.le g3
    have := mono (show x₀ - 2 * r ≤ x₀ + 4 * r by linarith)
    exact (min_le_left _ _).trans (by linarith)
  refine (min_le_right _ _).trans ?_
  have e1 : lag a R p (x₀ - 4 * r) ≤ s₁ - potential a p s₁ := by
    have := mono g
    have := le_envelope' (R := R) ha p (s := s₁) (x := s₁) (by linarith) le_rfl
    unfold lag at *
    linarith
  have e2 : s₂ - potential a p s₂ ≤ lag a R p (x₀ + 4 * r) := by
    unfold lag; rw [h3]; linarith
  calc ∑ i, push a r x₀ (p i)
      ≤ ∑ i, (kernel a (s₂ - p i) - kernel a (s₁ - p i)) :=
        Finset.sum_le_sum fun i _ ↦ push_le ha hr g g2 h h2
    _ = (s₂ - potential a p s₂) - (s₁ - potential a p s₁) := by
        rw [Finset.sum_sub_distrib]; unfold potential; ring
    _ ≤ _ := by linarith

end MMSE.Bounded
