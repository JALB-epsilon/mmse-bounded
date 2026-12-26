import Bounded.List
import Bounded.Hankel
import Bounded.Joint
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-! Zeros of a function of time and space inside a fixed circle. The number of zeros is
locally constant in time. The number of distinct zeros is constant near each time, except
possibly at that time. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I U : Set ℂ} {c t₀ : ℂ} {R : ℝ}

/-- Power sum of the zeros inside the circle, as a function of time. -/
def zeroSum (g : ℂ → ℂ → ℂ) (c : ℂ) (R : ℝ) (k : ℕ) (t : ℂ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ∮ z in C(c, R), z ^ k * logDeriv (g t) z

/-- The number of distinct zeros in the closed disc. -/
def distinctZeros (g : ℂ → ℂ → ℂ) (c : ℂ) (R : ℝ) (t : ℂ) : ℕ :=
  {z ∈ closedBall c R | g t z = 0}.ncard

theorem IsList.zeroSum_eq {t : ℂ} {n : ℕ} {p : Fin n → ℂ} {h : ℂ → ℂ}
    (hl : IsList (g t) U c R p h) (hR : 0 < R) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (k : ℕ) : zeroSum g c R k t = ∑ i, p i ^ k := by
  rw [zeroSum, hl.powerSum hR hUo hU, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

theorem IsList.distinct_eq {t : ℂ} {n : ℕ} {p : Fin n → ℂ} {h : ℂ → ℂ}
    (hl : IsList (g t) U c R p h) (hU : closedBall c R ⊆ U) :
    distinctZeros g c R t = (Finset.univ.image p).card := by
  rw [distinctZeros, ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [mem_setOf_eq, Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
  constructor
  · rintro ⟨hz, h0⟩
    exact (hl.zero_iff hU hz).mp h0
  · rintro ⟨i, rfl⟩
    have hz := ball_subset_closedBall (hl.mem i)
    exact ⟨hz, (hl.zero_iff hU hz).mpr ⟨i, rfl⟩⟩

theorem Joint.eventually_ne (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U)
    (hU : closedBall c R ⊆ U) (ht₀ : t₀ ∈ I) (hs : ∀ z ∈ sphere c R, g t₀ z ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, ∀ z ∈ sphere c R, g t z ≠ 0 :=
  (isCompact_sphere c R).eventually_forall_of_forall_eventually fun z hz ↦
    (hg.cont.continuousAt ((hI.prod hUo).mem_nhds
      ⟨ht₀, hU (sphere_subset_closedBall hz)⟩)).eventually_ne (hs z hz)

/-- Near a time without zeros on the circle the zeros form a list of fixed length, and
their power sums are holomorphic in time. -/
theorem Joint.exists_lists (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U) (hR : 0 < R)
    (hU : closedBall c R ⊆ U) (ht₀ : t₀ ∈ I) (hs : ∀ z ∈ sphere c R, g t₀ z ≠ 0) :
    ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ball t₀ ρ ⊆ I ∧
      (∀ k, DifferentiableOn ℂ (zeroSum g c R k) (ball t₀ ρ)) ∧
      ∀ t ∈ ball t₀ ρ, ∃ (p : Fin N → ℂ) (h : ℂ → ℂ), IsList (g t) U c R p h := by
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hg.eventually_ne hI hUo hU ht₀ hs).and (hI.eventually_mem ht₀))
  have hsU : sphere c R ⊆ U := sphere_subset_closedBall.trans hU
  have hd := hg.deriv_space hI hUo
  have hdiff (k : ℕ) : DifferentiableOn ℂ (zeroSum g c R k) (ball t₀ ρ) := by
    intro t ht
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds ht)
    have hsub {s : ℂ} (h : s ∈ closedBall t ε) : s ∈ closedBall t₀ ρ :=
      ball_subset_closedBall (hεs h)
    refine DifferentiableAt.const_mul (differentiableAt_circleIntegral hε hR.le ?_ ?_) _
    · simp only [logDeriv_apply]
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div ?_ ?_ ?_)
      · exact hd.cont.mono (prod_mono (fun s h ↦ (hρs (hsub h)).2) hsU)
      · exact hg.cont.mono (prod_mono (fun s h ↦ (hρs (hsub h)).2) hsU)
      · exact fun q hq ↦ (hρs (hsub hq.1)).1 q.2 hq.2
    · intro z hz
      simp only [logDeriv_apply]
      have hm : ball t ε ⊆ I := fun s h ↦ (hρs (hsub (ball_subset_closedBall h))).2
      exact (((hd.time z (hsU hz)).mono hm).div ((hg.time z (hsU hz)).mono hm)
        fun s h ↦ (hρs (hsub (ball_subset_closedBall h))).1 z hz).const_mul _
  have hlist {t : ℂ} (ht : t ∈ ball t₀ ρ) :
      ∃ (n : ℕ) (p : Fin n → ℂ) (h : ℂ → ℂ), IsList (g t) U c R p h := by
    obtain ⟨h1, h2⟩ := hρs (ball_subset_closedBall ht)
    exact exists_list hR hUo hU (hg.space t h2) h1
  obtain ⟨N, p₀, h₀, hl₀⟩ := hlist (mem_ball_self hρ)
  -- the number of zeros is an integer that depends continuously on time
  have hcont : ContinuousAt (zeroSum g c R 0) t₀ :=
    ((hdiff 0).differentiableAt (ball_mem_nhds t₀ hρ)).continuousAt
  obtain ⟨ρ', hρ', hN⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Metric.continuousAt_iff'.mp hcont 1 one_pos).and (ball_mem_nhds t₀ hρ))
  refine ⟨N, min ρ ρ', lt_min hρ hρ', fun t ht ↦
    (hρs (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) ht))).2,
    fun k ↦ (hdiff k).mono (ball_subset_ball (min_le_left _ _)), fun t ht ↦ ?_⟩
  obtain ⟨n, p, h, hl⟩ := hlist (ball_subset_ball (min_le_left _ _) ht)
  have h1 := (hN t (ball_subset_ball (min_le_right _ _) ht)).1
  rw [hl.zeroSum_eq hR hUo hU, hl₀.zeroSum_eq hR hUo hU, dist_eq_norm] at h1
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h1
  have h2 : n = N := by
    have h3 : |(n : ℤ) - N| < 1 := by
      have h4 : ((n : ℂ) - N) = (((n : ℤ) - N : ℤ) : ℂ) := by push_cast; ring
      rw [h4, Complex.norm_intCast] at h1
      exact_mod_cast h1
    have := Int.abs_lt_one_iff.mp h3
    omega
  subst h2
  exact ⟨p, h, hl⟩

/-- The determinant of power sums as a function of time. -/
def zeroDet (g : ℂ → ℂ → ℂ) (c : ℂ) (R : ℝ) (d : ℕ) (t : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin d ↦ zeroSum g c R ((i : ℕ) + j) t).det

theorem IsList.zeroDet_eq {t : ℂ} {n : ℕ} {p : Fin n → ℂ} {h : ℂ → ℂ}
    (hl : IsList (g t) U c R p h) (hR : 0 < R) (hUo : IsOpen U) (hU : closedBall c R ⊆ U)
    (d : ℕ) : zeroDet g c R d t = (powerMatrix d p).det := by
  unfold zeroDet powerMatrix
  congr 1
  ext i j
  exact hl.zeroSum_eq hR hUo hU _

theorem differentiableOn_zeroDet {s : Set ℂ}
    (h : ∀ k, DifferentiableOn ℂ (zeroSum g c R k) s) (d : ℕ) :
    DifferentiableOn ℂ (zeroDet g c R d) s := by
  unfold zeroDet
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact DifferentiableOn.fun_sum fun σ _ ↦
    (DifferentiableOn.fun_finset_prod fun i _ ↦ h _).const_smul _

/-- The number of distinct zeros is constant near `t₀`, except possibly at `t₀`. -/
theorem Joint.eventually_distinct (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U)
    (hR : 0 < R) (hU : closedBall c R ⊆ U) (ht₀ : t₀ ∈ I) (hs : ∀ z ∈ sphere c R, g t₀ z ≠ 0) :
    ∃ d, ∀ᶠ t in 𝓝[≠] t₀, distinctZeros g c R t = d := by
  obtain ⟨N, ρ, hρ, -, hdiff, hlist⟩ := hg.exists_lists hI hUo hR hU ht₀ hs
  have hbdd : ∀ t ∈ ball t₀ ρ, distinctZeros g c R t ≤ N := by
    intro t ht
    obtain ⟨p, h, hl⟩ := hlist t ht
    rw [hl.distinct_eq hU]
    simpa using Finset.card_image_le (s := Finset.univ) (f := p)
  -- the largest number of distinct zeros
  let D : Set ℕ := distinctZeros g c R '' ball t₀ ρ
  have hDne : D.Nonempty := ⟨_, t₀, mem_ball_self hρ, rfl⟩
  have hDb : BddAbove D := ⟨N, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  obtain ⟨t₁, ht₁, hd⟩ := Nat.sSup_mem hDne hDb
  refine ⟨sSup D, ?_⟩
  have han : AnalyticOnNhd ℂ (zeroDet g c R (sSup D)) (ball t₀ ρ) :=
    (differentiableOn_zeroDet hdiff _).analyticOnNhd isOpen_ball
  have hne : zeroDet g c R (sSup D) t₁ ≠ 0 := by
    obtain ⟨p, h, hl⟩ := hlist t₁ ht₁
    rw [hl.zeroDet_eq hR hUo hU]
    exact det_powerMatrix_ne_zero p (by rw [← hl.distinct_eq hU, hd])
  have hev : ∀ᶠ t in 𝓝[≠] t₀, zeroDet g c R (sSup D) t ≠ 0 := by
    refine (han t₀ (mem_ball_self hρ)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h0 ↦ hne ?_
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball t₀ ρ).isPreconnected (mem_ball_self hρ) h0 ht₁
  filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t₀ hρ)] with t ht htb
  refine le_antisymm (le_csSup hDb ⟨t, htb, rfl⟩) (not_lt.mp fun hlt ↦ ht ?_)
  obtain ⟨p, h, hl⟩ := hlist t htb
  rw [hl.zeroDet_eq hR hUo hU]
  exact det_powerMatrix_eq_zero p (by rwa [← hl.distinct_eq hU])

end MMSE.Bounded
