import Bounded.Fine
import Bounded.Tree

/-! The two factors with their projected zeros, seen from a slow path. The lag of the first list
increases and the lag of the second one decreases. -/

noncomputable section
open Set Metric Real MMSE.Motion

namespace MMSE.Bounded

/-- The lag at the position `x`, in coordinates that move with the drift `σ`. -/
def seen (α R : ℝ) {N : ℕ} (y : ℝ → Fin N → ℝ) (σ T t x : ℝ) : ℝ :=
  lag α R (y t) (x + σ * (t - T))

/-- The two factors and their projected zeros in moving coordinates. -/
structure Scene {N : ℕ} (k₀ k T R₁ B K J Φ α β κ X R : ℝ) (φ : ℂ → ℝ) (L : ℂ → ℂ →L[ℝ] ℝ)
    (g₁ g₂ : ℂ → ℂ → ℂ) (y₁ y₂ : ℝ → Fin N → ℝ) (S₀ S₁ : ℝ) : Prop where
  k₀_pos : 0 < k₀
  k₀_le : k₀ ≤ k
  one_le_α : 1 ≤ α
  K_pos : 0 < K
  B_nonneg : 0 ≤ B
  one_le_R₁ : 1 ≤ R₁
  κ_pos : 0 < κ
  R_pos : 0 < R
  rate : K ^ 2 / (4 * α) + β + κ ≤ k₀ / 2
  range : X + Φ + 2 * α * N ≤ R
  coord : Coordinate φ L 0 (2 * R₁) K J Φ
  re : ∀ z ∈ closedBall (0 : ℂ) R₁, φ z = z.re
  heat₁ : Heat g₁ k 0 univ univ
  heat₂ : Heat g₂ (-k) 0 univ univ
  swarm₁ : Swarm (K ^ 2) β Φ y₁ S₀ S₁
  swarm₂ : Swarm (K ^ 2) β Φ y₂ S₀ S₁
  list₁ : ∀ t ∈ Icc S₀ S₁, Listed (shift g₁ k T t) φ R₁ B (y₁ t)
  list₂ : ∀ t ∈ Icc S₀ S₁, Listed (shift g₂ (-k : ℝ) T t) φ R₁ B (y₂ t)

variable {N : ℕ} {k₀ k T R₁ B K J Φ α β κ X R : ℝ} {φ : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ}
  {g₁ g₂ : ℂ → ℂ → ℂ} {y₁ y₂ : ℝ → Fin N → ℝ} {S₀ S₁ t₀ t₁ : ℝ} {x g g' : ℝ → ℝ}

namespace Scene

theorem k_pos (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) : 0 < k :=
  h.k₀_pos.trans_le h.k₀_le

theorem α_pos (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) : 0 < α :=
  one_pos.trans_le h.one_le_α

private theorem below {σ t : ℝ} (hσ : |σ| = k) (hX : x t + k * |t - T| ≤ X) :
    x t + σ * (t - T) ≤ X := by
  have h1 : σ * (t - T) ≤ |σ * (t - T)| := le_abs_self _
  rw [abs_mul, hσ] at h1
  linarith

/-- Growth of the first lag along a slow path. -/
theorem grow₁ (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) (hab : t₀ ≤ t₁)
    (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hx : Slow x (k₀ / 2))
    (hX : ∀ t ∈ Icc t₀ t₁, x t + k * |t - T| ≤ X)
    (hg : ContinuousOn g (Icc t₀ t₁)) (hgd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt g (g' t) t)
    (hgl : ∀ t ∈ Ioo t₀ t₁, g' t ≤ κ * min 1 (load α (y₁ t) (x t + k * (t - T)))) :
    g t₁ - g t₀ ≤ seen α R y₁ k T t₁ (x t₁) - seen α R y₁ k T t₀ (x t₀) := by
  obtain ⟨hc, F, hF, hd⟩ := hx
  refine h.swarm₁.lag_right (x := fun t ↦ x t + k * (t - T)) h.α_pos (sq_nonneg K) h.κ_pos.le
    hab h0 h1 hF (by fun_prop) (fun t ht ↦ below (abs_of_pos h.k_pos) (hX t ht)) h.R_pos h.range
    (fun t ht hn ↦ ?_) hg hgd hgl
  obtain ⟨w, hw, hw'⟩ := hd t hn
  refine ⟨w + k, by simpa using hw.add (((hasDerivAt_id t).sub_const T).const_mul k), ?_⟩
  linarith [h.rate, h.k₀_le, (abs_le.mp hw').1]

/-- Decrease of the second lag along a slow path. -/
theorem grow₂ (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) (hab : t₀ ≤ t₁)
    (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hx : Slow x (k₀ / 2))
    (hX : ∀ t ∈ Icc t₀ t₁, x t + k * |t - T| ≤ X)
    (hg : ContinuousOn g (Icc t₀ t₁)) (hgd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt g (g' t) t)
    (hgl : ∀ t ∈ Ioo t₀ t₁, g' t ≤ κ * min 1 (load α (y₂ t) (x t + (-k) * (t - T)))) :
    g t₁ - g t₀ ≤ seen α R y₂ (-k) T t₀ (x t₀) - seen α R y₂ (-k) T t₁ (x t₁) := by
  obtain ⟨hc, F, hF, hd⟩ := hx
  refine h.swarm₂.lag_left (x := fun t ↦ x t + (-k) * (t - T)) h.α_pos (sq_nonneg K) h.κ_pos.le
    hab h0 h1 hF (by fun_prop)
    (fun t ht ↦ below (by rw [abs_neg, abs_of_pos h.k_pos]) (hX t ht)) h.R_pos h.range
    (fun t ht hn ↦ ?_) hg hgd hgl
  obtain ⟨w, hw, hw'⟩ := hd t hn
  refine ⟨w + -k, by simpa using hw.add (((hasDerivAt_id t).sub_const T).const_mul (-k)), ?_⟩
  linarith [h.rate, h.k₀_le, (abs_le.mp hw').2]

theorem mono₁ (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) (hab : t₀ ≤ t₁)
    (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hx : Slow x (k₀ / 2))
    (hX : ∀ t ∈ Icc t₀ t₁, x t + k * |t - T| ≤ X) :
    seen α R y₁ k T t₀ (x t₀) ≤ seen α R y₁ k T t₁ (x t₁) := by
  have := h.grow₁ (g := fun _ ↦ 0) (g' := fun _ ↦ 0) hab h0 h1 hx hX continuousOn_const
    (fun t _ ↦ hasDerivAt_const t _) fun t _ ↦ mul_nonneg h.κ_pos.le
      (le_min zero_le_one (load_nonneg h.α_pos _ _))
  linarith

theorem mono₂ (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) (hab : t₀ ≤ t₁)
    (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hx : Slow x (k₀ / 2))
    (hX : ∀ t ∈ Icc t₀ t₁, x t + k * |t - T| ≤ X) :
    seen α R y₂ (-k) T t₁ (x t₁) ≤ seen α R y₂ (-k) T t₀ (x t₀) := by
  have := h.grow₂ (g := fun _ ↦ 0) (g' := fun _ ↦ 0) hab h0 h1 hx hX continuousOn_const
    (fun t _ ↦ hasDerivAt_const t _) fun t _ ↦ mul_nonneg h.κ_pos.le
      (le_min zero_le_one (load_nonneg h.α_pos _ _))
  linarith

/-- The two lags together. -/
def height (α R : ℝ) (y₁ y₂ : ℝ → Fin N → ℝ) (k T : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  seen α R y₁ k T t (x t) - seen α R y₂ (-k) T t (x t)

theorem height_mono (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) (hab : t₀ ≤ t₁)
    (h0 : S₀ ≤ t₀) (h1 : t₁ ≤ S₁) (hx : Slow x (k₀ / 2))
    (hX : ∀ t ∈ Icc t₀ t₁, x t + k * |t - T| ≤ X) :
    height α R y₁ y₂ k T x t₀ ≤ height α R y₁ y₂ k T x t₁ :=
  sub_le_sub (h.mono₁ hab h0 h1 hx hX) (h.mono₂ hab h0 h1 hx hX)

/-- The straight path between two points. -/
theorem exists_line {a b u v ν : ℝ} (hab : a < b) (h : |v - u| ≤ ν * (b - a)) :
    ∃ x : ℝ → ℝ, Slow x ν ∧ x a = u ∧ x b = v ∧ ∀ t ∈ Icc a b, x t ≤ max u v := by
  have hd : 0 < b - a := by linarith
  refine ⟨_, Slow.linear u a (m := (v - u) / (b - a)) (by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; exact h), by simp, by field_simp; ring,
    fun t ht ↦ ?_⟩
  have h1 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hd.le
  have h2 : (t - a) / (b - a) ≤ 1 := by rw [div_le_one hd]; linarith [ht.2]
  have h3 : u + (v - u) / (b - a) * (t - a) =
      (1 - (t - a) / (b - a)) * u + (t - a) / (b - a) * v := by ring
  rw [h3]
  nlinarith [le_max_left u v, le_max_right u v]

/-- Many zeros near a place force the two lags to grow during a longer interval. -/
theorem jump (h : Scene k₀ k T R₁ B K J Φ α β κ X R φ L g₁ g₂ y₁ y₂ S₀ S₁) {t τ r u s : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (h0 : S₀ ≤ t - τ) (h1 : t + τ ≤ S₁) (hx : Slow x (k₀ / 2))
    (hu1 : |x (t + τ) - u| + 4 * r ≤ k₀ / 2 * τ) (hu0 : |x (t - τ) - u| + 4 * r ≤ k₀ / 2 * τ)
    (hX : ∀ v ∈ Icc (t - τ) (t + τ), max (x v) (u + k₀ / 2 * τ) + k * |v - T| ≤ X)
    (hs2 : s ≤ 2 * r)
    (hs : s ≤ ∑ i, push α r (u + k * (t - T)) (y₁ t i) ∨
      s ≤ ∑ i, push α r (u + (-k) * (t - T)) (y₂ t i)) :
    s ≤ height α R y₁ y₂ k T x (t + τ) - height α R y₁ y₂ k T x (t - τ) := by
  have hle1 : t - τ ≤ t := by linarith
  have hle2 : t ≤ t + τ := by linarith
  have hx' : ∀ v ∈ Icc (t - τ) (t + τ), x v + k * |v - T| ≤ X := fun v hv ↦
    (add_le_add (le_max_left _ _) le_rfl).trans (hX v hv)
  have hr4 : 4 * r ≤ k₀ / 2 * τ := by linarith [abs_nonneg (x (t + τ) - u)]
  have hline {p : ℝ} (hp : p ≤ u + k₀ / 2 * τ) {v : ℝ} (hv : v ∈ Icc (t - τ) (t + τ)) :
      p + k * |v - T| ≤ X :=
    (add_le_add (hp.trans (le_max_right _ _)) le_rfl).trans (hX v hv)
  have hend1 : x (t + τ) ≤ u + k₀ / 2 * τ := by
    linarith [(abs_le.mp (show |x (t + τ) - u| ≤ k₀ / 2 * τ by linarith)).2]
  have hend0 : x (t - τ) ≤ u + k₀ / 2 * τ := by
    linarith [(abs_le.mp (show |x (t - τ) - u| ≤ k₀ / 2 * τ by linarith)).2]
  -- lines from the two points at the time `t` to the path
  have hafter (c : ℝ) (hc : |c| = 4 * r) :
      ∃ l : ℝ → ℝ, Slow l (k₀ / 2) ∧ l t = u + c ∧ l (t + τ) = x (t + τ) ∧
        ∀ v ∈ Icc t (t + τ), l v + k * |v - T| ≤ X := by
    obtain ⟨l, a1, a2, a3, a4⟩ := exists_line (a := t) (b := t + τ) (u := u + c)
      (v := x (t + τ)) (ν := k₀ / 2) (by linarith) (by
        rw [show x (t + τ) - (u + c) = (x (t + τ) - u) - c by ring, add_sub_cancel_left]
        exact (abs_sub _ _).trans (by rw [hc]; exact hu1))
    refine ⟨l, a1, a2, a3, fun v hv ↦ hline ((a4 v hv).trans (max_le ?_ hend1))
      ⟨by linarith [hv.1], hv.2⟩⟩
    linarith [le_abs_self c]
  have hbefore (c : ℝ) (hc : |c| = 4 * r) :
      ∃ l : ℝ → ℝ, Slow l (k₀ / 2) ∧ l t = u + c ∧ l (t - τ) = x (t - τ) ∧
        ∀ v ∈ Icc (t - τ) t, l v + k * |v - T| ≤ X := by
    obtain ⟨l, a1, a2, a3, a4⟩ := exists_line (a := t - τ) (b := t) (u := x (t - τ))
      (v := u + c) (ν := k₀ / 2) (by linarith) (by
        rw [show u + c - x (t - τ) = c - (x (t - τ) - u) by ring, sub_sub_cancel]
        exact (abs_sub _ _).trans (by rw [hc]; linarith))
    refine ⟨l, a1, a3, a2, fun v hv ↦ hline ((a4 v hv).trans (max_le hend0 ?_))
      ⟨hv.1, by linarith [hv.2]⟩⟩
    linarith [le_abs_self c]
  have hc1 : |4 * r| = 4 * r := abs_of_pos (by positivity)
  have hc2 : |-(4 * r)| = 4 * r := by rw [abs_neg, hc1]
  have hspread {σ : ℝ} {y : ℝ → Fin N → ℝ} (hsum : s ≤ ∑ i, push α r (u + σ * (t - T)) (y t i)) :
      s ≤ seen α R y σ T t (u + 4 * r) - seen α R y σ T t (u + -(4 * r)) := by
    have h2 := lag_spread h.α_pos h.R_pos (y t) (u + σ * (t - T)) hr
    unfold seen
    rw [show u + 4 * r + σ * (t - T) = u + σ * (t - T) + 4 * r by ring,
      show u + -(4 * r) + σ * (t - T) = u + σ * (t - T) - 4 * r by ring]
    exact (le_min hs2 hsum).trans h2
  unfold height
  rcases hs with hs | hs
  · obtain ⟨l, a1, a2, a3, a4⟩ := hafter (4 * r) hc1
    obtain ⟨l', b1, b2, b3, b4⟩ := hbefore (-(4 * r)) hc2
    have e1 := h.mono₁ hle2 (by linarith) h1 a1 a4
    have e2 := h.mono₁ hle1 h0 (by linarith) b1 b4
    have e3 := h.mono₂ (by linarith : t - τ ≤ t + τ) h0 h1 hx hx'
    rw [a2, a3] at e1
    rw [b2, b3] at e2
    linarith [hspread hs]
  · obtain ⟨l, a1, a2, a3, a4⟩ := hafter (-(4 * r)) hc2
    obtain ⟨l', b1, b2, b3, b4⟩ := hbefore (4 * r) hc1
    have e1 := h.mono₂ hle2 (by linarith) h1 a1 a4
    have e2 := h.mono₂ hle1 h0 (by linarith) b1 b4
    have e3 := h.mono₁ (by linarith : t - τ ≤ t + τ) h0 h1 hx hx'
    rw [a2, a3] at e1
    rw [b2, b3] at e2
    linarith [hspread hs]

end Scene

end MMSE.Bounded
