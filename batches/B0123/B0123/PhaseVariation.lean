module

public import B0123.BoundaryValues
public import B0123.Variation

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Metric Set

theorem eq_of_exp_eq_of_continuousAt {φ : ℝ → ℝ} {x : ℝ} {w : ℂ} (hc : ContinuousAt φ x)
    (he : ∀ᶠ y in 𝓝 x, cexp (((2 * φ y : ℝ) : ℂ) * I) = w)
    (hx : cexp (((2 * φ x : ℝ) : ℂ) * I) = w) : ∀ᶠ y in 𝓝 x, φ y = φ x := by
  have hw0 : w ≠ 0 := hx ▸ Complex.exp_ne_zero _
  filter_upwards [he, Metric.tendsto_nhds.mp hc Real.pi Real.pi_pos] with y hy hd
  rw [Real.dist_eq] at hd
  have h1 : cexp (((2 * φ y - 2 * φ x : ℝ) : ℂ) * I) = 1 := by
    rw [show (((2 * φ y - 2 * φ x : ℝ) : ℂ) * I) =
      ((2 * φ y : ℝ) : ℂ) * I - ((2 * φ x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_sub, hy, hx, div_self hw0]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have h2 : 2 * φ y - 2 * φ x = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    norm_num at this
    linarith
  have h3 : |(n : ℝ)| < 1 := by
    have e : φ y - φ x = n * Real.pi := by linarith
    rw [e, abs_mul, abs_of_pos Real.pi_pos] at hd
    nlinarith [Real.pi_pos]
  have h4 : n = 0 := by
    rw [abs_lt] at h3
    have h5 : (-1 : ℤ) < n := by exact_mod_cast h3.1
    have h6 : n < 1 := by exact_mod_cast h3.2
    omega
  rw [h4, Int.cast_zero, zero_mul] at h2
  linarith

theorem eq_of_exp_eq_on_Ioo {φ : ℝ → ℝ} {α β : ℝ} {w : ℂ}
    (hc : ∀ y ∈ Ioo α β, ContinuousAt φ y)
    (he : ∀ y ∈ Ioo α β, cexp (((2 * φ y : ℝ) : ℂ) * I) = w) {p q : ℝ} (hp : p ∈ Ioo α β)
    (hq : q ∈ Ioo α β) (hpq : p ≤ q) : φ q = φ p :=
  eq_of_locallyConstant_Icc hpq fun y hy => by
    have hy' : y ∈ Ioo α β := ⟨hp.1.trans_le hy.1, hy.2.trans_lt hq.2⟩
    exact eq_of_exp_eq_of_continuousAt (hc y hy')
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy') fun z hz => he z hz) (he y hy')

theorem eventually_eq_right_of_exp_eq {φ : ℝ → ℝ} {x δ : ℝ} {w : ℂ} (hδ : 0 < δ)
    (hc : ∀ y ∈ Ico x (x + δ), ContinuousAt φ y)
    (he : ∀ y ∈ Ioo x (x + δ), cexp (((2 * φ y : ℝ) : ℂ) * I) = w) :
    ∀ᶠ y in 𝓝[>] x, φ y = φ x := by
  have hsub : Ioo x (x + δ) ∈ 𝓝[>] x := Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hsub] with y hy
  have hev : ∀ᶠ z in 𝓝[>] x, φ z = φ y := by
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact (eq_of_exp_eq_on_Ioo (fun y hy => hc y ⟨hy.1.le, hy.2⟩) he
      ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2.le).symm
  have hlim : Tendsto φ (𝓝[>] x) (𝓝 (φ x)) :=
    (hc x ⟨le_rfl, by linarith⟩).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm)) hlim

theorem eventually_eq_left_of_exp_eq {φ : ℝ → ℝ} {x δ : ℝ} {w : ℂ} (hδ : 0 < δ)
    (hc : ∀ y ∈ Ioc (x - δ) x, ContinuousAt φ y)
    (he : ∀ y ∈ Ioo (x - δ) x, cexp (((2 * φ y : ℝ) : ℂ) * I) = w) :
    ∀ᶠ y in 𝓝[<] x, φ y = φ x := by
  have hsub : Ioo (x - δ) x ∈ 𝓝[<] x := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hsub] with y hy
  have hev : ∀ᶠ z in 𝓝[<] x, φ z = φ y := by
    filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
    exact eq_of_exp_eq_on_Ioo (fun y hy => hc y ⟨hy.1, hy.2.le⟩) he
      hy ⟨hy.1.trans hz.1, hz.2⟩ hz.1.le
  have hlim : Tendsto φ (𝓝[<] x) (𝓝 (φ x)) :=
    (hc x ⟨by linarith, le_rfl⟩).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm)) hlim

theorem orderDifference_eq_zero {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : ℂ} (hAz : A z ≠ 0) (hBz : B z ≠ 0) :
    orderDifference A B z = 0 := by
  have h1 : analyticOrderNatAt A z = 0 := by
    simp [analyticOrderNatAt, (hA.analyticAt z).analyticOrderAt_eq_zero.mpr hAz]
  have h2 : analyticOrderNatAt B z = 0 := by
    simp [analyticOrderNatAt, (hB.analyticAt z).analyticOrderAt_eq_zero.mpr hBz]
  simp [orderDifference, h1, h2]

theorem continuousAt_im_comp_criticalPoint {lg : ℂ → ℂ} {x δ : ℝ}
    (hlg : DifferentiableOn ℂ lg (ball (criticalPoint x) δ)) {y : ℝ} (hy : |y - x| < δ) :
    ContinuousAt (fun y => (lg (criticalPoint y)).im) y := by
  have hmem : criticalPoint y ∈ ball (criticalPoint x) δ := by
    rwa [mem_ball, dist_criticalPoint]
  have hcp : Continuous criticalPoint := by
    unfold criticalPoint
    fun_prop
  exact Complex.continuous_im.continuousAt.comp
    ((hlg.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)).comp hcp.continuousAt)

theorem finite_zeros_Icc {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hc : F c ≠ 0)
    (a b : ℝ) : {t : ℝ | t ∈ Icc a b ∧ F (criticalPoint t) = 0}.Finite := by
  have hK : IsCompact (criticalPoint '' Icc a b) :=
    isCompact_Icc.image (by unfold criticalPoint; fun_prop)
  have hfin := Selberg.ZeroCount.finite_zeros_compact hF hc hK
  refine (hfin.preimage fun _ _ _ _ e => criticalPoint_injective e).subset ?_
  rintro t ⟨ht, hz⟩
  exact ⟨⟨t, ht, rfl⟩, hz⟩

theorem countable_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hc : F c ≠ 0) :
    {t : ℝ | F (criticalPoint t) = 0}.Countable := by
  have e : {t : ℝ | F (criticalPoint t) = 0} =
      ⋃ n : ℕ, {t : ℝ | t ∈ Icc (-(n : ℝ)) n ∧ F (criticalPoint t) = 0} := by
    refine Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact mem_iUnion.mpr ⟨n, ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, ht⟩
    · obtain ⟨n, -, hz⟩ := mem_iUnion.mp ht
      exact hz
  rw [e]
  exact countable_iUnion fun n => (finite_zeros_Icc hF hc _ _).countable

variable {ℓ A B : ℂ → ℂ} {v : ℝ → ℝ} {w : ℂ}

theorem exists_jump (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = cexp (ℓ s) * B s)
    (hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0) (hv : Continuous v)
    (hph : ∀ t : ℝ, A (criticalPoint t) ≠ 0 → B (criticalPoint t) ≠ 0 →
      cexp (((2 * (boundaryValue ℓ t + v t) : ℝ) : ℂ) * I) = w) (x : ℝ) :
    ∃ c₁ c₂ : ℝ, (∀ᶠ y in 𝓝[<] x, boundaryValue ℓ y + v y = c₁) ∧
      (∀ᶠ y in 𝓝[>] x, boundaryValue ℓ y + v y = c₂) ∧
      |c₂ - c₁| ≤ Real.pi * (analyticOrderNatAt A (criticalPoint x) +
        analyticOrderNatAt B (criticalPoint x)) := by
  obtain ⟨δ, hδ, lg, hlg, -, hiso, hval⟩ := exists_boundaryValue_local hℓ hA hB hid hB1 x
  set k : ℤ := orderDifference A B (criticalPoint x) with hk
  set φr : ℝ → ℝ := fun y => k * (Real.pi / 2) + (lg (criticalPoint y)).im + v y with hφr
  set φl : ℝ → ℝ := fun y => k * (-(Real.pi / 2)) + (lg (criticalPoint y)).im + v y with hφl
  have hcont : ∀ c : ℝ, ∀ y : ℝ, |y - x| < δ →
      ContinuousAt (fun y => c + (lg (criticalPoint y)).im + v y) y := fun c y hy =>
    (continuousAt_const.add (continuousAt_im_comp_criticalPoint hlg hy)).add hv.continuousAt
  have hright : ∀ y ∈ Ioo x (x + δ), boundaryValue ℓ y + v y = φr y := by
    intro y hy
    have hyx : |y - x| < δ := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    rw [hval y hyx (Or.inl (ne_of_gt hy.1)), arg_criticalPoint_sub_of_lt hy.1]
  have hleft : ∀ y ∈ Ioo (x - δ) x, boundaryValue ℓ y + v y = φl y := by
    intro y hy
    have hyx : |y - x| < δ := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    rw [hval y hyx (Or.inl (ne_of_lt hy.2)), arg_criticalPoint_sub_of_gt hy.2]
  have hzero : ∀ y : ℝ, y ≠ x → |y - x| < δ →
      cexp (((2 * (boundaryValue ℓ y + v y) : ℝ) : ℂ) * I) = w := fun y hy hyx =>
    hph y (hiso y hy hyx).1 (hiso y hy hyx).2
  refine ⟨φl x, φr x, ?_, ?_, ?_⟩
  · have := eventually_eq_left_of_exp_eq (φ := φl) (w := w) hδ
      (fun y hy => hcont _ y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]))
      (fun y hy => by
        rw [← hleft y hy]
        exact hzero y (ne_of_lt hy.2) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]))
    filter_upwards [this, Ioo_mem_nhdsLT (show x - δ < x by linarith)] with y h1 h2
    rw [hleft y h2, h1]
  · have := eventually_eq_right_of_exp_eq (φ := φr) (w := w) hδ
      (fun y hy => hcont _ y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]))
      (fun y hy => by
        rw [← hright y hy]
        exact hzero y (ne_of_gt hy.1) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]))
    filter_upwards [this, Ioo_mem_nhdsGT (show x < x + δ by linarith)] with y h1 h2
    rw [hright y h2, h1]
  · have e : φr x - φl x = k * Real.pi := by
      simp only [hφr, hφl]
      ring
    rw [e, hk, orderDifference]
    push_cast
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_comm]
    gcongr
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ analyticOrderNatAt A (criticalPoint x) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ analyticOrderNatAt B (criticalPoint x) := Nat.cast_nonneg _
    constructor <;> linarith

theorem eventually_eq_of_ne_zero (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = cexp (ℓ s) * B s)
    (hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0) (hv : Continuous v)
    (hph : ∀ t : ℝ, A (criticalPoint t) ≠ 0 → B (criticalPoint t) ≠ 0 →
      cexp (((2 * (boundaryValue ℓ t + v t) : ℝ) : ℂ) * I) = w) {x : ℝ}
    (hAx : A (criticalPoint x) ≠ 0) (hBx : B (criticalPoint x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, boundaryValue ℓ y + v y = boundaryValue ℓ x + v x := by
  obtain ⟨δ, hδ, lg, hlg, -, hiso, hval⟩ := exists_boundaryValue_local hℓ hA hB hid hB1 x
  have hk : orderDifference A B (criticalPoint x) = 0 := orderDifference_eq_zero hA hB hAx hBx
  set φ : ℝ → ℝ := fun y => (lg (criticalPoint y)).im + v y with hφ
  have heq : ∀ y : ℝ, |y - x| < δ → boundaryValue ℓ y + v y = φ y := by
    intro y hy
    rw [hval y hy (Or.inr hk), hk, hφ]
    simp
  have hball : ∀ᶠ y in 𝓝 x, |y - x| < δ := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    rwa [mem_ball, Real.dist_eq] at hy
  have hx0 : |x - x| < δ := by simp [hδ]
  have hexp : ∀ y : ℝ, |y - x| < δ → cexp (((2 * φ y : ℝ) : ℂ) * I) = w := by
    intro y hy
    rw [← heq y hy]
    by_cases hyx : y = x
    · subst hyx
      exact hph y hAx hBx
    · exact hph y (hiso y hyx hy).1 (hiso y hyx hy).2
  have hφe : ∀ᶠ y in 𝓝 x, φ y = φ x :=
    eq_of_exp_eq_of_continuousAt
      ((continuousAt_im_comp_criticalPoint hlg hx0).add hv.continuousAt)
      (hball.mono hexp) (hexp x hx0)
  filter_upwards [hball, hφe] with y hy h
  rw [heq y hy, heq x hx0, h]

theorem abs_sub_le_sum_orders (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = cexp (ℓ s) * B s)
    (hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0) (hv : Continuous v)
    (hph : ∀ t : ℝ, A (criticalPoint t) ≠ 0 → B (criticalPoint t) ≠ 0 →
      cexp (((2 * (boundaryValue ℓ t + v t) : ℝ) : ℂ) * I) = w) {a b : ℝ} (hab : a ≤ b)
    (ha : A (criticalPoint a) * B (criticalPoint a) ≠ 0)
    (hb : A (criticalPoint b) * B (criticalPoint b) ≠ 0) (S : Finset ℝ)
    (hS : (S : Set ℝ) = {t : ℝ | A (criticalPoint t) * B (criticalPoint t) = 0} ∩ Ioo a b) :
    |(boundaryValue ℓ b + v b) - (boundaryValue ℓ a + v a)| ≤
      ∑ x ∈ S, Real.pi * (analyticOrderNatAt A (criticalPoint x) +
        analyticOrderNatAt B (criticalPoint x)) :=
  abs_sub_le_sum_jumps (f := fun t => boundaryValue ℓ t + v t)
    (E := {t : ℝ | A (criticalPoint t) * B (criticalPoint t) = 0}) S.card a b hab ha hb S rfl hS
    (fun _ _ hx => eventually_eq_of_ne_zero hℓ hA hB hid hB1 hv hph (left_ne_zero_of_mul hx)
      (right_ne_zero_of_mul hx))
    (fun x _ => exists_jump hℓ hA hB hid hB1 hv hph x)

end B0123
