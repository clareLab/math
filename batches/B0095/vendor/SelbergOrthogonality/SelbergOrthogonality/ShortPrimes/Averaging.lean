module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Selberg.ShortPrimes

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {a b K : ℝ} (hab : a ≤ b)
    (hK : ∀ x ∈ Icc a b, |f x| ≤ K) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := K) measure_Ioc_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact hK x (Ioc_subset_Icc_self hx)

theorem integrableOn_prod_of_bdd {f : ℝ × ℝ → ℝ} (hf : Measurable f) {a b c d K : ℝ}
    (hK : ∀ p ∈ Icc a b ×ˢ Icc c d, |f p| ≤ K) : IntegrableOn f (Ioc a b ×ˢ Ioc c d) := by
  have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  refine Measure.integrableOn_of_bounded (M := K)
    ((measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
    (Filter.Eventually.of_forall fun p hp => ?_)
  rw [Real.norm_eq_abs]
  exact hK p (hsub hp)

theorem intervalIntegrable_parametric_left {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hf : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d)) :
    IntervalIntegrable (fun s => ∫ t in c..d, f s t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  have h : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf
  exact h.integral_prod_left

theorem intervalIntegrable_parametric_right {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hf : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d)) :
    IntervalIntegrable (fun t => ∫ s in a..b, f s t) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hab]
  have h : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf
  exact h.integral_prod_right

theorem meanSquare_shift_of_delta {E : ℝ → ℝ} (hEm : Measurable E)
    (hEb : ∀ R : ℝ, ∃ K : ℝ, ∀ y, |y| ≤ R → |E y| ≤ K) {c₁ c₂ X h M : ℝ} (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X)
    (hJ : ∀ η ∈ Icc 0 (3 * h / (c₁ * X)),
      ∫ y in c₁ * X..(c₂ + 1) * X, (E ((1 + η) * y) - E y) ^ 2 ≤ M) :
    ∫ x in c₁ * X..c₂ * X, (E (x + h) - E x) ^ 2 ≤ (2 + 6 * (1 + 1 / c₁)) * M := by
  set p := c₁ * X with hp
  set q := c₂ * X with hq
  set L := h / (c₁ * X) with hL
  set δa := 2 * L with hδa
  set δb := 3 * L with hδb
  have hp0 : 0 < p := mul_pos hc₁ hX
  have hpq : p ≤ q := by rw [hp, hq]; nlinarith
  have hq1 : q + h ≤ (c₂ + 1) * X := by rw [hq]; nlinarith
  have hp1 : p ≤ (c₂ + 1) * X := by linarith
  have hL0 : 0 < L := div_pos hh hp0
  have hδab : δa ≤ δb := by linarith
  have hδa0 : 0 ≤ δa := by linarith
  have hδb0 : 0 ≤ δb := by linarith
  set R := (1 + δb) * ((c₂ + 1) * X) with hR
  obtain ⟨K, hK⟩ := hEb R
  have hR0 : 0 ≤ R := by rw [hR]; nlinarith
  have hsqb : ∀ u v : ℝ, 0 ≤ u → u ≤ R → 0 ≤ v → v ≤ R → |(E u - E v) ^ 2| ≤ (2 * K) ^ 2 := by
    intro u v hu1 hu2 hv1 hv2
    have h1 := hK u (abs_le.mpr ⟨by linarith, hu2⟩)
    have h2 := hK v (abs_le.mpr ⟨by linarith, hv2⟩)
    rw [abs_of_nonneg (sq_nonneg _)]
    have h3 : |E u - E v| ≤ 2 * K := by
      have := abs_sub (E u) (E v)
      linarith
    have := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs] at this
  have hxR : ∀ x δ : ℝ, 0 ≤ x → x ≤ (c₂ + 1) * X → 0 ≤ δ → δ ≤ δb → (1 + δ) * x ≤ R := by
    intro x δ hx1 hx2 hd1 hd2
    rw [hR]
    have : (1 + δ) * x ≤ (1 + δb) * x := by nlinarith
    have : (1 + δb) * x ≤ (1 + δb) * ((c₂ + 1) * X) := by nlinarith
    linarith
  have hxR' : ∀ x : ℝ, 0 ≤ x → x ≤ (c₂ + 1) * X → x ≤ R := by
    intro x hx1 hx2
    have := hxR x 0 hx1 hx2 le_rfl hδb0
    linarith
  set D : ℝ → ℝ := fun x => (E (x + h) - E x) ^ 2 with hD
  set J : ℝ → ℝ → ℝ := fun δ x => (E ((1 + δ) * x) - E x) ^ 2 with hJdef
  set F : ℝ → ℝ → ℝ := fun δ x => (E ((1 + δ) * x) - E (x + h)) ^ 2 with hF
  set Φ : ℝ → ℝ → ℝ := fun η x => (E ((1 + η) * (x + h)) - E (x + h)) ^ 2 with hΦ
  have mD : Measurable D := ((hEm.comp (measurable_id.add_const h)).sub hEm).pow_const 2
  have mJ : Measurable (Function.uncurry J) :=
    ((hEm.comp ((measurable_const.add measurable_fst).mul measurable_snd)).sub
      (hEm.comp measurable_snd)).pow_const 2
  have mF : Measurable (Function.uncurry F) :=
    ((hEm.comp ((measurable_const.add measurable_fst).mul measurable_snd)).sub
      (hEm.comp (measurable_snd.add_const h))).pow_const 2
  have mΦ : Measurable (Function.uncurry Φ) :=
    ((hEm.comp ((measurable_const.add measurable_fst).mul (measurable_snd.add_const h))).sub
      (hEm.comp (measurable_snd.add_const h))).pow_const 2
  have mJs : ∀ δ, Measurable (J δ) := fun δ =>
    ((hEm.comp ((measurable_const.mul measurable_id))).sub hEm).pow_const 2
  have mFs : ∀ δ, Measurable (F δ) := fun δ =>
    ((hEm.comp ((measurable_const.mul measurable_id))).sub
      (hEm.comp (measurable_id.add_const h))).pow_const 2
  have mΦs : ∀ η, Measurable (Φ η) := fun η =>
    ((hEm.comp ((measurable_const.mul (measurable_id.add_const h)))).sub
      (hEm.comp (measurable_id.add_const h))).pow_const 2
  have hq2 : q ≤ (c₂ + 1) * X := (le_add_of_nonneg_right hh.le).trans hq1
  have hx0 (x : ℝ) (hx : p ≤ x) : 0 ≤ x := hp0.le.trans hx
  have hxH0 (x : ℝ) (hx : p ≤ x) : 0 ≤ x + h := add_nonneg (hx0 x hx) hh.le
  have hxH1 (x : ℝ) (hx : x ≤ q) : x + h ≤ (c₂ + 1) * X :=
    (add_le_add hx le_rfl).trans hq1
  have hJb (δ x : ℝ) (hδ : δ ∈ Icc 0 δb) (hx : p ≤ x) (hx' : x ≤ (c₂ + 1) * X) :
      |J δ x| ≤ (2 * K) ^ 2 :=
    hsqb _ _ (mul_nonneg (by linarith only [hδ.1]) (hx0 x hx))
      (hxR x δ (hx0 x hx) hx' hδ.1 hδ.2) (hx0 x hx) (hxR' x (hx0 x hx) hx')
  have hFb (δ x : ℝ) (hδ : δ ∈ Icc 0 δb) (hx : x ∈ Icc p q) : |F δ x| ≤ (2 * K) ^ 2 :=
    hsqb _ _ (mul_nonneg (by linarith only [hδ.1]) (hx0 x hx.1))
      (hxR x δ (hx0 x hx.1) (hx.2.trans hq2) hδ.1 hδ.2)
      (hxH0 x hx.1) (hxR' (x + h) (hxH0 x hx.1) (hxH1 x hx.2))
  have hΦb (η x : ℝ) (hη : η ∈ Icc 0 δb) (hx : x ∈ Icc p q) : |Φ η x| ≤ (2 * K) ^ 2 :=
    hsqb _ _ (mul_nonneg (by linarith only [hη.1]) (hxH0 x hx.1))
      (hxR (x + h) η (hxH0 x hx.1) (hxH1 x hx.2) hη.1 hη.2)
      (hxH0 x hx.1) (hxR' (x + h) (hxH0 x hx.1) (hxH1 x hx.2))
  have iD : IntervalIntegrable D volume p q :=
    intervalIntegrable_of_bdd mD hpq fun x hx =>
      hsqb _ _ (hxH0 x hx.1) (hxR' (x + h) (hxH0 x hx.1) (hxH1 x hx.2))
        (hx0 x hx.1) (hxR' x (hx0 x hx.1) (hx.2.trans hq2))
  have iJs : ∀ δ ∈ Icc 0 δb, ∀ r, p ≤ r → r ≤ (c₂ + 1) * X → IntervalIntegrable (J δ) volume p r :=
    fun δ hδ r hr1 hr2 => intervalIntegrable_of_bdd (mJs δ) hr1 fun x hx =>
      hJb δ x hδ hx.1 (hx.2.trans hr2)
  have iFs : ∀ δ ∈ Icc 0 δb, IntervalIntegrable (F δ) volume p q :=
    fun δ hδ => intervalIntegrable_of_bdd (mFs δ) hpq fun x hx => hFb δ x hδ hx
  have iΦs : ∀ x ∈ Icc p q, IntervalIntegrable (fun η => Φ η x) volume 0 δb := by
    intro x hx
    refine intervalIntegrable_of_bdd (f := fun η => Φ η x) ?_ hδb0 fun η hη => hΦb η x hη hx
    exact ((hEm.comp ((measurable_const.add measurable_id).mul measurable_const)).sub
      measurable_const).pow_const 2
  have iJ : IntegrableOn (Function.uncurry J) (Ioc δa δb ×ˢ Ioc p q) :=
    integrableOn_prod_of_bdd mJ fun z hz =>
      hJb z.1 z.2 ⟨hδa0.trans hz.1.1, hz.1.2⟩ hz.2.1 (hz.2.2.trans hq2)
  have iF : IntegrableOn (Function.uncurry F) (Ioc δa δb ×ˢ Ioc p q) :=
    integrableOn_prod_of_bdd mF fun z hz => hFb z.1 z.2 ⟨hδa0.trans hz.1.1, hz.1.2⟩ hz.2
  have iΦ : IntegrableOn (Function.uncurry Φ) (Ioc 0 δb ×ˢ Ioc p q) :=
    integrableOn_prod_of_bdd mΦ fun z hz => hΦb z.1 z.2 hz.1 hz.2
  have pJ := intervalIntegrable_parametric_left hδab hpq iJ
  have pF := intervalIntegrable_parametric_left hδab hpq iF
  have stepA : L * ∫ x in p..q, D x = ∫ δ in δa..δb, ∫ x in p..q, D x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    rw [hδa, hδb]
    ring
  have stepB : ∫ δ in δa..δb, ∫ x in p..q, D x ≤
      ∫ δ in δa..δb, (2 * (∫ x in p..q, J δ x) + 2 * ∫ x in p..q, F δ x) := by
    refine intervalIntegral.integral_mono_on hδab intervalIntegrable_const
      ((pJ.const_mul 2).add (pF.const_mul 2)) fun δ hδ => ?_
    have hδ' : δ ∈ Icc 0 δb := ⟨by linarith [hδ.1], hδ.2⟩
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((iJs δ hδ' q hpq hq2).const_mul 2)
        ((iFs δ hδ').const_mul 2)]
    refine intervalIntegral.integral_mono_on hpq iD
      (((iJs δ hδ' q hpq hq2).const_mul 2).add ((iFs δ hδ').const_mul 2))
      fun x _ => ?_
    simp only [hD, hJdef, hF]
    nlinarith [sq_nonneg (2 * E ((1 + δ) * x) - E (x + h) - E x)]
  have stepC : ∫ δ in δa..δb, (2 * (∫ x in p..q, J δ x) + 2 * ∫ x in p..q, F δ x) =
      2 * (∫ δ in δa..δb, ∫ x in p..q, J δ x) + 2 * ∫ δ in δa..δb, ∫ x in p..q, F δ x := by
    rw [intervalIntegral.integral_add (pJ.const_mul 2) (pF.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have stepD : ∫ δ in δa..δb, ∫ x in p..q, J δ x ≤ L * M := by
    have : ∫ δ in δa..δb, ∫ x in p..q, J δ x ≤ ∫ δ in δa..δb, M := by
      refine intervalIntegral.integral_mono_on hδab pJ intervalIntegrable_const fun δ hδ => ?_
      have hδ' : δ ∈ Icc 0 (3 * h / (c₁ * X)) := ⟨by linarith [hδ.1], by
        have := hδ.2
        rw [hδb, hL] at this
        rw [mul_div_assoc]
        exact this⟩
      refine le_trans ?_ (hJ δ hδ')
      refine intervalIntegral.integral_mono_interval le_rfl hpq hq2
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (iJs δ ⟨by linarith [hδ.1], hδ.2⟩ _ hp1 le_rfl)
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, hδa, hδb]
    ring
  have stepE : ∫ δ in δa..δb, ∫ x in p..q, F δ x = ∫ x in p..q, ∫ δ in δa..δb, F δ x := by
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [uIoc_of_le hδab, uIoc_of_le hpq]
    exact iF
  have hc1 : (0 : ℝ) ≤ 1 + 1 / c₁ := by positivity
  have stepF : ∀ x ∈ Icc p q, ∫ δ in δa..δb, F δ x ≤ (1 + 1 / c₁) * ∫ η in 0..δb, Φ η x := by
    intro x hx
    have hx0 : 0 < x := hp0.trans_le hx.1
    have hxh : 0 < x + h := by linarith
    set α := x / (x + h) with hα
    have hα0 : 0 < α := div_pos hx0 hxh
    have hα1 : α ≤ 1 := (div_le_one hxh).mpr (by linarith)
    have hαinv : α⁻¹ ≤ 1 + 1 / c₁ := by
      rw [hα, inv_div, add_div, div_self hx0.ne', add_le_add_iff_left,
        div_le_div_iff₀ hx0 hc₁]
      have : c₁ * X ≤ x := hx.1
      nlinarith
    have heq : ∀ δ, F δ x = Φ (α * δ + (α - 1)) x := by
      intro δ
      simp only [hF, hΦ]
      congr 3
      rw [hα]
      field_simp
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_comp_mul_add (fun η => Φ η x) hα0.ne', smul_eq_mul]
    have hlo : 0 ≤ α * δa + (α - 1) := by
      rw [hα, hδa, hL]
      rw [show x / (x + h) * (2 * (h / (c₁ * X))) + (x / (x + h) - 1) =
        (2 * h * x / (c₁ * X) - h) / (x + h) by field_simp; ring]
      refine div_nonneg ?_ hxh.le
      have : 2 * h * x / (c₁ * X) ≥ 2 * h := by
        rw [ge_iff_le, le_div_iff₀ hp0]
        nlinarith [hx.1]
      linarith
    have hmid : α * δa + (α - 1) ≤ α * δb + (α - 1) := by nlinarith
    have hhi : α * δb + (α - 1) ≤ δb := by nlinarith
    have hmono : ∫ η in α * δa + (α - 1)..α * δb + (α - 1), Φ η x ≤ ∫ η in 0..δb, Φ η x :=
      intervalIntegral.integral_mono_interval hlo hmid hhi
        (Filter.Eventually.of_forall fun η => sq_nonneg _) (iΦs x hx)
    have hnn : 0 ≤ ∫ η in α * δa + (α - 1)..α * δb + (α - 1), Φ η x :=
      intervalIntegral.integral_nonneg hmid fun η _ => sq_nonneg _
    calc α⁻¹ * ∫ η in α * δa + (α - 1)..α * δb + (α - 1), Φ η x
        ≤ (1 + 1 / c₁) * ∫ η in α * δa + (α - 1)..α * δb + (α - 1), Φ η x :=
          mul_le_mul_of_nonneg_right hαinv hnn
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hc1
  have pFr := intervalIntegrable_parametric_right hδab hpq iF
  have pΦr := intervalIntegrable_parametric_right hδb0 hpq iΦ
  have stepG : ∫ x in p..q, ∫ δ in δa..δb, F δ x ≤
      (1 + 1 / c₁) * ∫ x in p..q, ∫ η in 0..δb, Φ η x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hpq pFr (pΦr.const_mul _) stepF
  have stepH : ∫ x in p..q, ∫ η in 0..δb, Φ η x ≤ δb * M := by
    have hswap : ∫ x in p..q, ∫ η in 0..δb, Φ η x = ∫ η in 0..δb, ∫ x in p..q, Φ η x := by
      refine (intervalIntegral_intervalIntegral_swap ?_).symm
      rw [uIoc_of_le hδb0, uIoc_of_le hpq]
      exact iΦ
    rw [hswap]
    have : ∫ η in 0..δb, ∫ x in p..q, Φ η x ≤ ∫ η in 0..δb, M := by
      refine intervalIntegral.integral_mono_on hδb0
        (intervalIntegrable_parametric_left hδb0 hpq iΦ) intervalIntegrable_const fun η hη => ?_
      have hη' : η ∈ Icc 0 (3 * h / (c₁ * X)) := ⟨hη.1, by
        have := hη.2
        rw [hδb, hL] at this
        rw [mul_div_assoc]
        exact this⟩
      refine le_trans ?_ (hJ η hη')
      have hshift : ∫ x in p..q, Φ η x = ∫ y in p + h..q + h, J η y := by
        rw [← intervalIntegral.integral_comp_add_right (J η) h]
      rw [hshift]
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hq1
        (Filter.Eventually.of_forall fun x => sq_nonneg _) (iJs η hη _ hp1 le_rfl)
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have total : L * ∫ x in p..q, D x ≤ L * ((2 + 6 * (1 + 1 / c₁)) * M) := by
    rw [stepA]
    refine stepB.trans ?_
    rw [stepC, stepE]
    have := stepG.trans (mul_le_mul_of_nonneg_left stepH hc1)
    have e : δb = 3 * L := rfl
    rw [e] at this
    have hfin : L * ((2 + 6 * (1 + 1 / c₁)) * M) =
        2 * (L * M) + 2 * ((1 + 1 / c₁) * (3 * L * M)) := by ring
    rw [hfin]
    exact add_le_add (mul_le_mul_of_nonneg_left stepD (by norm_num))
      (mul_le_mul_of_nonneg_left this (by norm_num))
  exact le_of_mul_le_mul_left total hL0

end Selberg.ShortPrimes
