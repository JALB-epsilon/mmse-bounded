import Match.Family

/-! The leading coefficient of the equation at a balanced zero. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Nat
namespace MMSE.Symm
open SamplingLaw.CompactLaw Low Bounded.Tilt

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {w a : ℂ} {m : ℕ} {g h : ℂ → ℂ}

/-- Value and logarithmic derivative of a local factor. -/
def lead (g : ℂ → ℂ) (w : ℂ) : ℂ := g w * Complex.exp (-(w * (deriv g w/g w)))

lemma lead_mul (hg : DifferentiableAt ℂ g w) (hh : DifferentiableAt ℂ h w) (hg0 : g w ≠ 0)
    (hh0 : h w ≠ 0) : lead (fun z => g z*h z) w = lead g w * lead h w := by
  unfold lead
  have h1 : deriv (fun z => g z*h z) w/(g w*h w) = deriv g w/g w + deriv h w/h w := by
    rw [(hg.hasDerivAt.fun_mul hh.hasDerivAt).deriv]
    field_simp
  rw [h1, mul_add, neg_add, Complex.exp_add]
  ring

lemma lead_exp (c w : ℂ) : lead (fun z => Complex.exp (c*z)) w = 1 := by
  unfold lead
  have h1 : HasDerivAt (fun z => Complex.exp (c*z)) (Complex.exp (c*w)*(c*1)) w :=
    ((hasDerivAt_id' w).const_mul c).cexp
  rw [h1.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), ← Complex.exp_add,
    show c*w + -(w*(c*1)) = 0 by ring, Complex.exp_zero]

lemma lead_ne (hg : g w ≠ 0) : lead g w ≠ 0 := mul_ne_zero hg (Complex.exp_ne_zero _)

lemma lead_congr (h1 : g =ᶠ[𝓝 w] h) : lead g w = lead h w := by
  unfold lead
  rw [h1.deriv_eq, h1.eq_of_nhds]

lemma iterated_shift_pow (m i : ℕ) (w : ℂ) :
    iteratedDeriv i (fun z : ℂ => (z-w)^m) w = if i = m then (m ! : ℂ) else 0 := by
  have h1 := congrFun (iteratedDeriv_comp_sub_const i (fun z : ℂ => z^m) w) w
  rw [h1, sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

/-- The local factor in terms of the moments. -/
lemma factor_values (hw : Order μ w m) (hg : AnalyticAt ℂ g w)
    (he : ∀ᶠ z in 𝓝 w, M μ z = (z-w)^m*g z) :
    moment μ m 0 w = m ! * g w ∧ moment μ (m+1) 0 w = (m+1)! * deriv g w := by
  have hp (k : ℕ) : ContDiffAt ℂ k (fun z : ℂ => (z-w)^m) w := by fun_prop
  have key (k : ℕ) : moment μ k 0 w = ∑ i ∈ Finset.range (k+1),
      (k.choose i:ℂ) * (if i = m then (m ! : ℂ) else 0) * iteratedDeriv (k-i) g w := by
    rw [← iterated hw.compact k, (show M μ =ᶠ[𝓝 w] fun z => (z-w)^m*g z from he).iteratedDeriv_eq,
      iteratedDeriv_fun_mul (hp k) hg.contDiffAt]
    exact Finset.sum_congr rfl fun i _ => by rw [iterated_shift_pow]
  constructor
  · rw [key m, Finset.sum_eq_single m]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hm
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
  · rw [key (m+1), Finset.sum_eq_single m]
    · rw [if_pos rfl, Nat.add_sub_cancel_left, iteratedDeriv_one, Nat.choose_succ_self_right,
        Nat.factorial_succ]
      push_cast
      ring
    · intro i _ hi
      simp [hi]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm

/-- The velocity of a branch at time zero. -/
lemma branch_slope (b : Branches μ w m) (ha : a ∈ zeros m) (hg : AnalyticAt ℂ g w)
    (hg0 : g w ≠ 0) (he : ∀ᶠ z in 𝓝 w, M μ z = (z-w)^m*g z) :
    deriv (b.x a) 0 = deriv g w/g w := by
  obtain ⟨h1,h2⟩ := factor_values b.ord hg he
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : ((m+1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  have hx := (b.analytic ha).differentiableAt.hasDerivAt
  have hx0 := b.x_zero ha
  have hH := simple (mem_zeros.mp ha)
  -- the rescaled equation divided by the time
  have h3 : ∀ᶠ t in 𝓝[≠] (0:ℂ), t⁻¹ * (H m).eval (b.x a t) =
      -(m ! / moment μ m 0 w) * profile μ w 0 (m+1) t (b.x a t) := by
    filter_upwards [(b.root a ha).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    rw [b.ord.expand0, profile_step b.ord.compact, zero_add] at ht
    have h4 := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ ht0')
    have hM := b.ord.high
    field_simp at h4 ⊢
    linear_combination h4
  have h4 : Tendsto (fun t => t⁻¹ * (H m).eval (b.x a t)) (𝓝[≠] 0)
      (𝓝 ((H m).derivative.eval a * deriv (b.x a) 0)) := by
    have h5 : HasDerivAt (fun t => (H m).eval (b.x a t))
        ((H m).derivative.eval a * deriv (b.x a) 0) 0 := by
      have h6 := (H m).hasDerivAt (b.x a 0)
      rw [hx0] at h6
      have h7 : HasDerivAt (fun y => (H m).eval y) ((H m).derivative.eval a) (b.x a 0) := by
        rw [hx0]; exact h6
      exact h7.comp 0 hx
    have h6 := h5.tendsto_slope_zero
    simpa [hx0, mem_zeros.mp ha] using h6
  have h5 : Tendsto (fun t => -(m ! / moment μ m 0 w) * profile μ w 0 (m+1) t (b.x a t)) (𝓝[≠] 0)
      (𝓝 (-(m ! / moment μ m 0 w) * profile μ w 0 (m+1) 0 a)) := by
    have h6 : ContinuousAt (fun t => profile μ w 0 (m+1) t (b.x a t)) 0 :=
      ContinuousAt.comp (g := Function.uncurry (profile μ w 0 (m+1))) (f := fun t => (t,b.x a t))
        (profile_cont b.ord.compact w 0 (m+1)).continuousAt
        (continuousAt_id.prodMk (b.analytic ha).continuousAt)
    have h7 := h6.tendsto
    simp only [hx0] at h7
    exact (h7.mono_left nhdsWithin_le_nhds).const_mul _
  have h6 := tendsto_nhds_unique h4 (h5.congr' (h3.mono fun t ht => ht.symm))
  rw [profile_zero, zero_add, H_eval, mem_zeros.mp ha, mul_zero, zero_sub, h1, h2] at h6
  field_simp at h6 ⊢
  linear_combination h6

/-- The leading coefficient of one term. -/
lemma coef_limit (b : Branches μ w (m+1)) (ha : a ∈ zeros (m+1)) (hg : AnalyticAt ℂ g w)
    (hg0 : g w ≠ 0) (he : ∀ᶠ z in 𝓝 w, M μ z = (z-w)^(m+1)*g z) :
    Tendsto (fun t => b.coef a t/t^m) (𝓝[≠] 0)
      (𝓝 ((Complex.exp (-a^2/2) * ((m+1:ℂ) * (H m).eval a)) * lead g w)) := by
  have hx0 := b.x_zero ha
  have hs := branch_slope b ha hg hg0 he
  obtain ⟨h1,-⟩ := factor_values b.ord hg he
  have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hd : ContinuousAt (dslope (b.x a) 0) 0 :=
    continuousAt_dslope_same.mpr (b.analytic ha).differentiableAt
  have hp : ContinuousAt (fun t => profile μ w 1 m t (b.x a t)) 0 :=
    ContinuousAt.comp (g := Function.uncurry (profile μ w 1 m)) (f := fun t => (t,b.x a t))
      (profile_cont b.ord.compact w 1 m).continuousAt
      (continuousAt_id.prodMk (b.analytic ha).continuousAt)
  have h2 : ContinuousAt (fun t => Complex.exp (-(w * dslope (b.x a) 0 t)) *
      Complex.exp (-(b.x a t)^2/2) * profile μ w 1 m t (b.x a t)) 0 :=
    (((continuousAt_const.mul hd).neg.cexp).mul
      ((((b.analytic ha).continuousAt.pow 2).neg.div_const 2).cexp)).mul hp
  have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [dslope_same, hx0, hs, profile_zero, add_comm 1 m, h1, Nat.factorial_succ] at h3
  have e : Complex.exp (-(w*(deriv g w/g w))) * Complex.exp (-a^2/2) *
      ((((m+1)*m ! : ℕ):ℂ) * g w * ((H m).eval a/(m ! : ℂ))) =
      (Complex.exp (-a^2/2) * ((m+1:ℂ) * (H m).eval a)) * lead g w := by
    unfold lead
    push_cast
    field_simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [Branches.coef, Branches.point, b.ord.expand1]
  field_simp

/-- A law with a local factor at a zero of given order. -/
structure Local (μ : Measure ℝ) (w : ℂ) (m : ℕ) (g : ℂ → ℂ) : Prop where
  order : Order μ w (m+1)
  an : AnalyticAt ℂ g w
  ne : g w ≠ 0
  eq : ∀ᶠ z in 𝓝 w, M μ z = (z-w)^(m+1)*g z

/-- **The leading coefficient** of the equation at a balanced zero. -/
theorem balanced_eq {l : Filter ℝ} [l.NeBot] {g₁ g₂ g₃ g₄ : ℂ → ℂ} (hl : l ≤ 𝓝[>] 0)
    (hag : Agreement μ ν l) (hw : w ≠ 0) (h₁ : Local μ w m g₁) (h₂ : Local (mirror μ) w m g₂)
    (h₃ : Local ν w m g₃) (h₄ : Local (mirror ν) w m g₄) :
    lead g₁ w + lead g₂ w = lead g₃ w + lead g₄ w := by
  obtain ⟨b₁⟩ := h₁.order.branches
  obtain ⟨b₂⟩ := h₂.order.branches
  obtain ⟨b₃⟩ := h₃.order.branches
  obtain ⟨b₄⟩ := h₄.order.branches
  obtain ⟨a,ha⟩ : (zeros (m+1)).Nonempty := by
    rw [← Finset.card_pos, zeros_card]; omega
  have h5 : ∀ᶠ t in 𝓝[≠] (0:ℂ), b₁.coef a t/t^m + b₂.coef a t/t^m =
      b₃.coef a t/t^m + b₄.coef a t/t^m := by
    filter_upwards [single_root b₁ b₂ b₃ b₄ hw hl hag a, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    rw [b₁.part_of_mem ha, b₂.part_of_mem ha, b₃.part_of_mem ha, b₄.part_of_mem ha,
      b₁.term_eq ha ht0', b₂.term_eq ha ht0', b₃.term_eq ha ht0', b₄.term_eq ha ht0',
      ← mul_add, ← mul_add, ← mul_add, ← mul_add] at ht
    have h6 := mul_left_cancel₀ (Complex.exp_ne_zero _) (mul_left_cancel₀
      (Complex.exp_ne_zero _) ht)
    rw [← add_div, ← add_div, h6]
  have h6 := tendsto_nhds_unique (((coef_limit b₁ ha h₁.an h₁.ne h₁.eq).add
    (coef_limit b₂ ha h₂.an h₂.ne h₂.eq)).congr' h5)
      ((coef_limit b₃ ha h₃.an h₃.ne h₃.eq).add (coef_limit b₄ ha h₄.an h₄.ne h₄.eq))
  rw [← mul_add, ← mul_add] at h6
  have hH : (H m).eval a ≠ 0 := by
    have := simple (mem_zeros.mp ha)
    rw [H_deriv_eval] at this
    exact right_ne_zero_of_mul this
  exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) hH)) h6

end MMSE.Symm
