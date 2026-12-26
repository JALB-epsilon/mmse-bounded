import Bounded.Heat

/-! The time derivative near a moving zero of constant multiplicity, and what it says about
its velocity. No assumption is made that the zeros are simple. -/

noncomputable section
open Set Metric Real Filter Topology

namespace MMSE.Bounded

variable {g : ℂ → ℂ → ℂ} {I U : Set ℂ} {t₀ y : ℂ} {ε : ℝ} {b : ℂ → ℂ}

theorem Joint.iterate (hg : Joint g I U) (hI : IsOpen I) (hU : IsOpen U) (n : ℕ) :
    Joint (fun t z ↦ iteratedDeriv n (g t) z) I U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv_space hI hU

theorem Joint.iterate_comm (hg : Joint g I U) (hI : IsOpen I) (hU : IsOpen U) (n : ℕ) {t : ℂ}
    (ht : t ∈ I) : ∀ z ∈ U, deriv (fun s ↦ iteratedDeriv n (g s) z) t =
      iteratedDeriv n (fun w ↦ deriv (fun s ↦ g s w) t) z := by
  induction n with
  | zero => intro z _; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro z hz
    simp only [iteratedDeriv_succ]
    rw [(hg.iterate hI hU n).deriv_comm hI hU ht hz]
    exact EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hz) ih)

/-- The first derivative that does not vanish at a zero. -/
theorem iteratedDeriv_factor (k : ℕ) : ∀ {f e : ℂ → ℂ}, AnalyticAt ℂ e y →
    (∀ᶠ z in 𝓝 y, f z = (z - y) ^ k * e z) → iteratedDeriv k f y = k.factorial * e y := by
  induction k with
  | zero => intro f e _ h; simpa using h.self_of_nhds
  | succ k ih =>
    intro f e he h
    rw [iteratedDeriv_succ']
    have h1 : ∀ᶠ z in 𝓝 y, deriv f z = (z - y) ^ k * ((k + 1) * e z + (z - y) * deriv e z) := by
      filter_upwards [h.eventually_nhds, he.eventually_analyticAt] with z hz hez
      have h2 : HasDerivAt (fun z ↦ (z - y) ^ (k + 1) * e z)
          (((k + 1 : ℕ) : ℂ) * (z - y) ^ k * 1 * e z + (z - y) ^ (k + 1) * deriv e z) z :=
        (((hasDerivAt_id z).sub_const y).pow (k + 1)).mul hez.differentiableAt.hasDerivAt
      rw [EventuallyEq.deriv_eq hz, h2.deriv]
      push_cast
      ring
    rw [ih ((analyticAt_const.mul he).add ((analyticAt_id.sub analyticAt_const).mul he.deriv)) h1,
      Nat.factorial_succ]
    push_cast
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id, sub_self]
    ring

/-- Local form of a function and its time derivative at a zero moving with multiplicity `m`.
The case `m = 0` is included. -/
theorem Joint.exists_residue (hg : Joint g I U) (hI : IsOpen I) (hUo : IsOpen U) (ht₀ : t₀ ∈ I)
    {m : ℕ} (hε : 0 < ε) (hεU : closedBall y ε ⊆ U) (hb0 : b t₀ = y)
    (hbd : DifferentiableAt ℂ b t₀)
    (hl : ∀ᶠ t in 𝓝 t₀, ∃ h : ℂ → ℂ, IsList (g t) U y ε (fun _ : Fin m ↦ b t) h) :
    ∃ δ e : ℂ → ℂ, AnalyticAt ℂ δ y ∧ AnalyticAt ℂ e y ∧ δ y ≠ 0 ∧
      (∀ᶠ z in 𝓝 y, g t₀ z = (z - y) ^ m * δ z) ∧
      (∀ᶠ z in 𝓝 y, (z - y) * deriv (fun s ↦ g s z) t₀ = (z - y) ^ m * e z) ∧
      e y = -(m * deriv b t₀) * δ y := by
  have hyU : y ∈ U := hεU (mem_closedBall_self hε.le)
  have hyn := hUo.mem_nhds hyU
  obtain ⟨δ, hδ⟩ := hl.self_of_nhds
  have hδa : AnalyticAt ℂ δ y := hδ.diff.analyticAt hyn
  have hδ0 : δ y ≠ 0 := hδ.ne y (mem_closedBall_self hε.le)
  have hfac : ∀ᶠ z in 𝓝 y, g t₀ z = (z - y) ^ m * δ z := by
    filter_upwards [hyn] with z hz
    rw [hδ.eq z hz, hb0]
    simp
  set u : ℂ → ℂ := fun z ↦ deriv (fun s ↦ g s z) t₀ with hu
  have hua : AnalyticAt ℂ u y := ((hg.deriv_time hI hUo).space t₀ ht₀).analyticAt hyn
  rcases m with _ | k
  · refine ⟨δ, fun z ↦ (z - y) * u z, hδa, (analyticAt_id.sub analyticAt_const).mul hua, hδ0,
      hfac, Eventually.of_forall fun z ↦ by simp [hu], by simp⟩
  have hzero : ∀ᶠ t in 𝓝 t₀, ∀ i < k + 1, iteratedDeriv i (g t) (b t) = 0 :=
    hl.mono fun t ⟨h, ht⟩ ↦ (ht.iteratedDeriv_const hUo hεU (ht.mem ⟨0, k.succ_pos⟩)).1
  have hvel (i : ℕ) (hi : i < k + 1) :
      iteratedDeriv i u y = -(deriv b t₀ * iteratedDeriv (i + 1) (g t₀) y) := by
    have h1 := (hg.iterate hI hUo i).velocity hI hUo ht₀ hbd.hasDerivAt (by rw [hb0]; exact hyU)
      (hzero.mono fun t ht ↦ ht i hi)
    rw [hb0] at h1
    rw [iteratedDeriv_succ, ← hg.iterate_comm hI hUo i ht₀ y hyU]
    linear_combination h1
  have h0 := hzero.self_of_nhds
  rw [hb0] at h0
  have hord : (k : ℕ∞) ≤ analyticOrderAt u y :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hua).mpr fun i hi ↦ by
      rw [hvel i (by omega), h0 (i + 1) (by omega), mul_zero, neg_zero]
  obtain ⟨e, he, heq⟩ := (natCast_le_analyticOrderAt hua).mp hord
  refine ⟨δ, e, hδa, he, hδ0, hfac, ?_, ?_⟩
  · filter_upwards [heq] with z hz
    rw [show deriv (fun s ↦ g s z) t₀ = u z from rfl, hz, smul_eq_mul]
    ring
  · have h1 := iteratedDeriv_factor k he (heq.mono fun z hz ↦ hz)
    have h2 := iteratedDeriv_factor (k + 1) hδa hfac
    rw [hvel k (by omega), h2, Nat.factorial_succ] at h1
    have h3 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    refine mul_left_cancel₀ h3 ?_
    rw [← h1]
    push_cast
    ring

end MMSE.Bounded
