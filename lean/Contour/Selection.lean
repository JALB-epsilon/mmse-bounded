import Contour.Profile
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace MMSE.Symm
open SamplingLaw.CompactLaw

/-! # Persistence and selection of zeros without an argument principle -/

private lemma zero_of_boundary {g : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : Differentiable ℂ g)
    (hb : ∀ z ∈ sphere a r, ‖g a‖ < ‖g z‖) :
    ∃ z ∈ closedBall a r, g z = 0 := by
  by_contra! h
  have hn : ∀ z ∈ closure (ball a r), g z ≠ 0 := by rwa [closure_ball a hr.ne']
  have ha : a ∈ ball a r := mem_ball_self hr
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨a,ha⟩ (hg.diffContOnCl.inv hn)
  rw [frontier_ball a hr.ne'] at hz
  have hle : ‖(g a)⁻¹‖ ≤ ‖(g z)⁻¹‖ := hm (subset_closure ha)
  rw [norm_inv, norm_inv] at hle
  exact (not_le_of_gt (one_div_lt_one_div_of_lt
    (norm_pos_iff.mpr (hn _ (subset_closure ha))) (hb z hz))) (by simpa using hle)

theorem select_zero {G : ℂ → ℂ → ℂ} {a : ℂ}
    (hc : Continuous (Function.uncurry G)) (hd : ∀ t ≠ 0, Differentiable ℂ (G t))
    (ha : G 0 a = 0) (hiso : ∀ᶠ z in 𝓝[≠] a, G 0 z ≠ 0) :
    ∃ x : ℂ → ℂ, Tendsto x (𝓝 0) (𝓝 a) ∧ (∀ᶠ t in 𝓝 0, G t (x t) = 0) := by
  obtain ⟨R,hR,hiso⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hiso)
  have near (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝 (0:ℂ), ∃ z, G t z = 0 ∧ dist z a < ε := by
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hε)
    have hb : ∀ᶠ t in 𝓝 (0:ℂ), ∀ z ∈ sphere a r, ‖G t a‖ < ‖G t z‖ := by
      apply (isCompact_sphere a r).eventually_forall_of_forall_eventually
      intro z hz
      have hd' := mem_sphere.mp hz
      have hne : z ≠ a := dist_pos.mp (hd' ▸ hr : 0 < dist z a)
      have hv := hiso (hd'.trans_lt (lt_min_iff.mp hr').1) hne
      have he : Continuous (fun p : ℂ × ℂ => G p.1 a) :=
        hc.comp (continuous_fst.prodMk continuous_const)
      apply he.norm.continuousAt.eventually_lt hc.norm.continuousAt
      simpa only [Function.uncurry_apply_pair, ha, norm_zero] using norm_pos_iff.mpr hv
    filter_upwards [hb] with t ht
    by_cases he : t = 0
    · exact ⟨a, he.symm ▸ ha, by simpa using hε⟩
    obtain ⟨z,hz,h⟩ := zero_of_boundary hr (hd _ he) ht
    exact ⟨z,h,(mem_closedBall.mp hz).trans_lt (lt_min_iff.mp hr').2⟩
  let S := fun t => {z | G t z = 0}
  have closed (t) : IsClosed (S t) :=
    isClosed_eq (f:=G t) (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
  have sel (t) : ∃ z, (S t).Nonempty → z ∈ S t ∧ infDist a (S t) = dist a z := by
    by_cases h : (S t).Nonempty
    · obtain ⟨z,hz,hz'⟩ := (closed t).exists_infDist_eq_dist h a
      exact ⟨z,fun _ => ⟨hz,hz'⟩⟩
    exact ⟨a,fun h' => False.elim (h h')⟩
  choose x hx using sel
  refine ⟨x, Metric.tendsto_nhds.mpr (fun ε hε => ?_), ?_⟩
  · filter_upwards [near ε hε] with t ht
    obtain ⟨z,hz,hz'⟩ := ht
    rw [dist_comm, ← (hx t ⟨z,hz⟩).2]
    exact (infDist_le_dist_of_mem (show z ∈ S t from hz)).trans_lt (by rwa [dist_comm])
  · filter_upwards [near 1 zero_lt_one] with t ht
    obtain ⟨z,hz,_⟩ := ht
    exact (hx t ⟨z,hz⟩).1

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {w a : ℂ}

lemma Order.select (h : Order μ w m) (ha : a ∈ zeros m) :
    ∃ x : ℂ → ℂ, Tendsto x (𝓝 0) (𝓝 a) ∧
      (∀ᶠ t in 𝓝 0, moment μ 0 (t^2) (w+t*x t) = 0) := by
  have hz : profile μ w 0 m 0 a = 0 := by simp [profile_zero,mem_zeros.mp ha]
  have hh : ∀ᶠ z in 𝓝[≠] a, profile μ w 0 m 0 z ≠ 0 := by
    have hh' : (↑(zeros m) \ {a} : Set ℂ)ᶜ ∈ 𝓝 a :=
      ((zeros m).finite_toSet.diff).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh', self_mem_nhdsWithin] with z hz' hza
    exact (h.profile_nonzero _).mpr fun hm => hz' ⟨hm,hza⟩
  obtain ⟨x,hx,he⟩ := select_zero (profile_cont h.compact w 0 m)
    (fun _ ht => h.profile_diff ht) hz hh
  refine ⟨x,hx,?_⟩
  filter_upwards [he] with t ht
  rw [h.expand0, ht, mul_zero]

end MMSE.Symm
