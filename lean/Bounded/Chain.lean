import Bounded.Sized
import Bounded.Heat

/-! Lower bounds passed along a segment by overlapping discs, and reflections. -/

noncomputable section
open Set Metric Real Filter Topology ComplexConjugate

namespace MMSE.Bounded

variable {G : ℂ → ℂ} {c c' : ℂ} {r M : ℝ}

/-- A lower bound at one point passes to every nearby disc. -/
theorem Sized.near {B : ℝ} (hG : Sized G c r B M) (hr : 0 < r) (hM : 0 < M)
    (hc : ‖c' - c‖ ≤ 3 * r) : ∃ w ∈ closedBall c' r, exp (B - 245 * M) ≤ ‖G w‖ := by
  obtain ⟨y, hy, h⟩ := hG.common_height hG hr hM c'.im
  have h1 : ‖(⟨c'.re, y⟩ : ℂ) - c'‖ ≤ r := by
    have e : (⟨c'.re, y⟩ : ℂ) - c' = ((y - c'.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨⟨c'.re, y⟩, mem_closedBall_iff_norm.mpr h1, (h _ ?_ rfl).1⟩
  rw [mem_closedBall_iff_norm]
  calc _ = ‖((⟨c'.re, y⟩ : ℂ) - c') + (c' - c)‖ := by congr 1; ring
    _ ≤ r + 3 * r := (norm_add_le _ _).trans (add_le_add h1 hc)
    _ ≤ _ := by linarith

/-- A lower bound passed along a segment inside a convex set. -/
theorem sized_chain {U : Set ℂ} (hU : Convex ℝ U) (hG : DifferentiableOn ℂ G U)
    (hup : ∀ z ∈ U, ‖G z‖ ≤ exp M) (hr : 0 < r) (hM : 0 < M) (n : ℕ) (hc : ball c (32 * r) ⊆ U)
    (hc' : ball c' (32 * r) ⊆ U) (hlow : ∃ w ∈ closedBall c r, exp (-M) ≤ ‖G w‖)
    (hd : ‖c' - c‖ ≤ 3 * r * n) : Sized G c' r 0 (245 ^ n * M) := by
  have hone (n : ℕ) : M ≤ 245 ^ n * M := le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num))
  have hmk {p : ℂ} {m : ℕ} (hp : ball p (32 * r) ⊆ U)
      (hl : ∃ w ∈ closedBall p r, exp (-(245 ^ m * M)) ≤ ‖G w‖) : Sized G p r 0 (245 ^ m * M) :=
    ⟨hG.mono hp, fun z hz ↦ (hup z (hp hz)).trans (exp_le_exp.mpr (by linarith [hone m])),
      by simpa using hl⟩
  induction n generalizing c' with
  | zero =>
    have h0 : c' = c := by
      rw [Nat.cast_zero, mul_zero] at hd
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)
    subst h0
    exact hmk (m := 0) hc' (by simpa using hlow)
  | succ n ih =>
    -- the previous center on the segment
    set θ : ℝ := n / (n + 1) with hθ
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hn]; linarith
    set p : ℂ := c + θ * (c' - c) with hp
    have hpU : ball p (32 * r) ⊆ U := fun z hz ↦ by
      have h1 : z - p + c ∈ U := hc (by
        rw [mem_ball_iff_norm, add_sub_cancel_right]; exact mem_ball_iff_norm.mp hz)
      have h2 : z - p + c' ∈ U := hc' (by
        rw [mem_ball_iff_norm, add_sub_cancel_right]; exact mem_ball_iff_norm.mp hz)
      have h3 := hU h1 h2 (sub_nonneg.mpr hθ1) hθ0 (by ring)
      convert h3 using 1
      simp only [Complex.real_smul]
      push_cast
      rw [hp]
      ring
    push_cast at hd
    have h1 : ‖p - c‖ ≤ 3 * r * n := by
      rw [hp, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0]
      calc _ ≤ θ * (3 * r * (n + 1)) := mul_le_mul_of_nonneg_left hd hθ0
        _ = _ := by rw [hθ]; field_simp
    have h2 : ‖c' - p‖ ≤ 3 * r := by
      have e : c' - p = ((1 - θ : ℝ) : ℂ) * (c' - c) := by rw [hp]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
      calc _ ≤ (1 - θ) * (3 * r * (n + 1)) :=
            mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hθ1)
        _ = _ := by rw [hθ]; field_simp; ring
    obtain ⟨w, hw, hl⟩ := (ih hpU h1).near hr (by positivity) h2
    refine hmk hc' ⟨w, hw, ?_⟩
    rw [pow_succ]
    refine le_trans (le_of_eq ?_) hl
    congr 1; ring

/-- Reflection of a sized function that is symmetric about the real axis. -/
theorem Sized.mirror {B : ℝ} (h : Sized (fun u ↦ G (-u)) (-conj c) r B M)
    (hG : Differentiable ℂ G) (hs : ∀ u, ‖G (conj u)‖ = ‖G u‖) : Sized G c r B M := by
  have e1 (z : ℂ) : ‖-conj z - -conj c‖ = ‖z - c‖ := by
    rw [neg_sub_neg, ← map_sub, RCLike.norm_conj, norm_sub_rev]
  have e2 (z : ℂ) : ‖G (- -conj z)‖ = ‖G z‖ := by rw [neg_neg, hs]
  refine ⟨hG.differentiableOn, fun z hz ↦ ?_, ?_⟩
  · have h1 := h.upper (-conj z) (by rw [mem_ball_iff_norm, e1]; exact mem_ball_iff_norm.mp hz)
    rwa [e2] at h1
  · obtain ⟨w, hw, hl⟩ := h.lower
    refine ⟨-conj w, ?_, ?_⟩
    · rw [mem_closedBall_iff_norm, ← e1, map_neg, Complex.conj_conj, neg_neg]
      exact mem_closedBall_iff_norm.mp hw
    · have h2 := e2 (-conj w)
      rw [map_neg, Complex.conj_conj, neg_neg] at h2
      rwa [← h2]

/-- Reflection of the space variable. -/
theorem Heat.reflect {g : ℂ → ℂ → ℂ} {a a₀ : ℂ} (h : Heat g a a₀ univ univ) :
    Heat (fun t z ↦ g t (-z)) (-a) a₀ univ univ := by
  have hs (t : ℂ) : Differentiable ℂ (g t) := differentiableOn_univ.mp (h.joint.space t trivial)
  refine ⟨⟨?_, fun z _ ↦ h.joint.time (-z) trivial, fun t _ ↦
    ((hs t).comp differentiable_neg).differentiableOn⟩, fun t _ z _ ↦ ?_⟩
  · have h1 : Continuous fun w : ℂ × ℂ ↦ (w.1, -w.2) := by fun_prop
    exact h.joint.cont.comp h1.continuousOn fun _ _ ↦ ⟨trivial, trivial⟩
  · have h1 : deriv (fun z ↦ g t (-z)) = fun z ↦ -deriv (g t) (-z) :=
      funext fun z ↦ deriv_comp_neg _ _
    have h2 : deriv (fun z ↦ -deriv (g t) (-z)) z = deriv (deriv (g t)) (-z) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    rw [h1, h2, h.eq t trivial (-z) trivial]
    ring

end MMSE.Bounded
