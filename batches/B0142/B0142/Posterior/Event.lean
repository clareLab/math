module

public import B0142.CorrelationInequality.Sets
public import B0142.GaussianRotation.Affine
public import B0142.Posterior.Correlation
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

theorem measureReal_compl_mul_le {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hL : IsClosed L) (hLc : Convex ℝ L) (hLs : ∀ x ∈ L, -x ∈ L) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real Kᶜ *
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real Lᶜ ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Kᶜ ∩ Lᶜ) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have h := gaussian_correlation_inequality hK hKc hKs hL hLc hLs
  have h' : γ.real K * γ.real L ≤ γ.real (K ∩ L) := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have hu := measureReal_union_add_inter (μ := γ) (s := K) hL.measurableSet
  rw [measureReal_compl hK.measurableSet, measureReal_compl hL.measurableSet, ← compl_union,
    measureReal_compl (hK.measurableSet.union hL.measurableSet), probReal_univ]
  nlinarith

theorem rotated_sublevel_closed_convex_symm {M : EuclideanSpace ℝ (Fin d) → ℝ} (hMc : Continuous M)
    (hMv : ConvexOn ℝ univ M) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed {z | M ((√2)⁻¹ • (u + z)) + M ((√2)⁻¹ • (u - z)) ≤ s} ∧
      Convex ℝ {z | M ((√2)⁻¹ • (u + z)) + M ((√2)⁻¹ • (u - z)) ≤ s} ∧
      ∀ z ∈ {z | M ((√2)⁻¹ • (u + z)) + M ((√2)⁻¹ • (u - z)) ≤ s},
        -z ∈ {z | M ((√2)⁻¹ • (u + z)) + M ((√2)⁻¹ • (u - z)) ≤ s} := by
  refine ⟨isClosed_le (by fun_prop) continuous_const, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
    obtain rfl : b = 1 - a := by linarith
    have e₁ : (√2)⁻¹ • (u + (a • z₁ + (1 - a) • z₂)) =
        a • ((√2)⁻¹ • (u + z₁)) + (1 - a) • ((√2)⁻¹ • (u + z₂)) := by module
    have e₂ : (√2)⁻¹ • (u - (a • z₁ + (1 - a) • z₂)) =
        a • ((√2)⁻¹ • (u - z₁)) + (1 - a) • ((√2)⁻¹ • (u - z₂)) := by module
    rw [e₁, e₂]
    have h₁ := hMv.2 (mem_univ ((√2)⁻¹ • (u + z₁))) (mem_univ ((√2)⁻¹ • (u + z₂))) ha hb hab
    have h₂ := hMv.2 (mem_univ ((√2)⁻¹ • (u - z₁))) (mem_univ ((√2)⁻¹ • (u - z₂))) ha hb hab
    simp only [smul_eq_mul] at h₁ h₂
    nlinarith
  · intro z hz
    simp only [mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg] at hz ⊢
    linarith

theorem setOf_lt_min_eq {α : Type*} (φ : α → ℝ) {s : ℝ} (hs : s < 4) :
    {z | s < min (φ z) 4} = {z | φ z ≤ s}ᶜ := by
  ext z
  simp only [mem_ofPred_eq, mem_compl_iff, not_le, lt_min_iff, hs, and_true]

theorem setOf_lt_min_eq_empty {α : Type*} (φ : α → ℝ) {s : ℝ} (hs : 4 ≤ s) :
    {z | s < min (φ z) 4} = ∅ := by
  ext z
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  exact (min_le_right _ _).trans hs

theorem rotation_correlation {M N : EuclideanSpace ℝ (Fin d) → ℝ} (hMc : Continuous M)
    (hNc : Continuous N) (hMv : ConvexOn ℝ univ M) (hNv : ConvexOn ℝ univ N)
    (hM0 : ∀ y, 0 ≤ M y) (hN0 : ∀ y, 0 ≤ N y) (u : EuclideanSpace ℝ (Fin d)) :
    (∫ z, min (M ((√2)⁻¹ • (u + z)) + M ((√2)⁻¹ • (u - z))) 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
      ∫ z, min (N ((√2)⁻¹ • (u + z)) + N ((√2)⁻¹ • (u - z))) 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
    ∫ z, min (M ((√2)⁻¹ • (u + z)) + M ((√2)⁻¹ • (u - z))) 4 *
      min (N ((√2)⁻¹ • (u + z)) + N ((√2)⁻¹ • (u - z))) 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  refine integral_mul_integral_le_of_superlevel (C := 4) (Continuous.measurable (by fun_prop))
    (Continuous.measurable (by fun_prop))
    (fun z ↦ le_min (add_nonneg (hM0 _) (hM0 _)) (by norm_num))
    (fun z ↦ le_min (add_nonneg (hN0 _) (hN0 _)) (by norm_num))
    (fun z ↦ min_le_right _ _) (fun z ↦ min_le_right _ _) fun s t ↦ ?_
  rcases lt_or_ge s 4 with hs | hs
  · rcases lt_or_ge t 4 with ht | ht
    · rw [setOf_lt_min_eq _ hs, setOf_lt_min_eq _ ht]
      obtain ⟨hK, hKc, hKs⟩ := rotated_sublevel_closed_convex_symm hMc hMv u s
      obtain ⟨hL, hLc, hLs⟩ := rotated_sublevel_closed_convex_symm hNc hNv u t
      exact measureReal_compl_mul_le hK hKc hKs hL hLc hLs
    · rw [setOf_lt_min_eq_empty _ ht, measureReal_empty, mul_zero]
      exact measureReal_nonneg
  · rw [setOf_lt_min_eq_empty _ hs, measureReal_empty, zero_mul]
    exact measureReal_nonneg

theorem integral_sq_sub_integral_le_of_correlation {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {a b : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) {C : ℝ} (haC : ∀ x, |a x| ≤ C) (hbC : ∀ x, |b x| ≤ C)
    (hab : (∫ x, a x ∂ν) * ∫ x, b x ∂ν ≤ ∫ x, a x * b x ∂ν) (c : ℝ) :
    ∫ x, (a x - ∫ y, a y ∂ν) ^ 2 ∂ν ≤ ∫ x, (a x + b x - c) ^ 2 ∂ν := by
  set A := ∫ y, a y ∂ν with hA
  set B := ∫ y, b y ∂ν with hB
  have ia : Integrable a ν := integrable_of_abs_le_const ha haC
  have ib : Integrable b ν := integrable_of_abs_le_const hb hbC
  have ia2 : Integrable (fun x ↦ a x ^ 2) ν :=
    integrable_of_abs_le_const (ha.pow_const 2) (C := C ^ 2) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (haC x) 2
  have ib2 : Integrable (fun x ↦ b x ^ 2) ν :=
    integrable_of_abs_le_const (hb.pow_const 2) (C := C ^ 2) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbC x) 2
  have iab : Integrable (fun x ↦ a x * b x) ν :=
    integrable_of_abs_le_const (ha.mul hb) (C := C * C) fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (haC x) (hbC x) (abs_nonneg _) ((abs_nonneg _).trans (haC x))
  have e1 : ∫ x, (a x - A) ^ 2 ∂ν = ∫ x, a x ^ 2 ∂ν - A ^ 2 := by
    have : (fun x ↦ (a x - A) ^ 2) = fun x ↦ a x ^ 2 - 2 * A * a x + A ^ 2 := by
      funext x
      ring
    rw [this, integral_add (ia2.sub' (ia.const_mul _)) (integrable_const _),
      integral_sub ia2 (ia.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul, ← hA]
    ring
  have e2 : ∫ x, (b x - B) ^ 2 ∂ν = ∫ x, b x ^ 2 ∂ν - B ^ 2 := by
    have : (fun x ↦ (b x - B) ^ 2) = fun x ↦ b x ^ 2 - 2 * B * b x + B ^ 2 := by
      funext x
      ring
    rw [this, integral_add (ib2.sub' (ib.const_mul _)) (integrable_const _),
      integral_sub ib2 (ib.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul, ← hB]
    ring
  have e3 : ∫ x, (a x + b x - c) ^ 2 ∂ν = ∫ x, a x ^ 2 ∂ν + ∫ x, b x ^ 2 ∂ν +
      2 * ∫ x, a x * b x ∂ν - 2 * c * A - 2 * c * B + c ^ 2 := by
    have : (fun x ↦ (a x + b x - c) ^ 2) = fun x ↦ a x ^ 2 + b x ^ 2 + 2 * (a x * b x) -
        2 * c * a x - 2 * c * b x + c ^ 2 := by
      funext x
      ring
    rw [this, integral_add ((((ia2.fun_add ib2).fun_add (iab.const_mul _)).sub'
        (ia.const_mul _)).sub'
        (ib.const_mul _)) (integrable_const _),
      integral_sub (((ia2.fun_add ib2).fun_add (iab.const_mul _)).sub' (ia.const_mul _))
        (ib.const_mul _),
      integral_sub ((ia2.fun_add ib2).fun_add (iab.const_mul _)) (ia.const_mul _),
      integral_add (ia2.fun_add ib2) (iab.const_mul _), integral_add ia2 ib2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, ← hA, ← hB]
  have hB2 : 0 ≤ ∫ x, (b x - B) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  rw [e1, e3]
  nlinarith [sq_nonneg (A + B - c)]

theorem sq_min_add_min_sub_two_le {m n m' n' : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hm' : 0 ≤ m')
    (hn' : 0 ≤ n') :
    (min (m + m') 4 + min (n + n') 4 - 2) ^ 2 ≤
      (if m + n ≤ 2 then 2 * (m + n - 1) ^ 2 else 36) +
        (if m' + n' ≤ 2 then 2 * (m' + n' - 1) ^ 2 else 36) := by
  have ha0 : 0 ≤ min (m + m') 4 := le_min (by linarith) (by norm_num)
  have hb0 : 0 ≤ min (n + n') 4 := le_min (by linarith) (by norm_num)
  have ha4 : min (m + m') 4 ≤ 4 := min_le_right _ _
  have hb4 : min (n + n') 4 ≤ 4 := min_le_right _ _
  have h36 : (min (m + m') 4 + min (n + n') 4 - 2) ^ 2 ≤ 36 := by nlinarith
  split_ifs with h₁ h₂
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    nlinarith [sq_nonneg (m + n - m' - n')]
  · nlinarith [sq_nonneg (m + n - 1)]
  · nlinarith [sq_nonneg (m' + n' - 1)]
  · linarith

theorem sq_div_sub_le {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hs : 0 < m + n) :
    (m / (m + n) - m) ^ 2 ≤ (m + n - 1) ^ 2 := by
  have hx0 : 0 ≤ m / (m + n) := div_nonneg hm hs.le
  have hx1 : m / (m + n) ≤ 1 := (div_le_one hs).2 (by linarith)
  have e : m / (m + n) - m = m / (m + n) * (1 - (m + n)) := by
    field_simp
  rw [e, mul_pow]
  have h1 : (m / (m + n)) ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 - (m + n)) ^ 2 = (m + n - 1) ^ 2 := by ring
  rw [h2]
  nlinarith [sq_nonneg (m + n - 1)]

theorem sq_div_add_div_sub_min_le {m n m' n' : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hm' : 0 ≤ m')
    (hn' : 0 ≤ n') (hs : 0 < m + n) (hs' : 0 < m' + n') :
    (m / (m + n) + m' / (m' + n') - min (m + m') 4) ^ 2 ≤
      (if m + n ≤ 2 then 2 * (m + n - 1) ^ 2 else 16) +
        (if m' + n' ≤ 2 then 2 * (m' + n' - 1) ^ 2 else 16) := by
  have hx0 : 0 ≤ m / (m + n) := div_nonneg hm hs.le
  have hx1 : m / (m + n) ≤ 1 := (div_le_one hs).2 (by linarith)
  have hy0 : 0 ≤ m' / (m' + n') := div_nonneg hm' hs'.le
  have hy1 : m' / (m' + n') ≤ 1 := (div_le_one hs').2 (by linarith)
  have ha0 : 0 ≤ min (m + m') 4 := le_min (by linarith) (by norm_num)
  have ha4 : min (m + m') 4 ≤ 4 := min_le_right _ _
  have h16 : (m / (m + n) + m' / (m' + n') - min (m + m') 4) ^ 2 ≤ 16 := by nlinarith
  split_ifs with h₁ h₂
  · rw [min_eq_left (by linarith)]
    have k₁ := sq_div_sub_le hm hn hs
    have k₂ := sq_div_sub_le hm' hn' hs'
    nlinarith [sq_nonneg (m / (m + n) - m - (m' / (m' + n') - m'))]
  · nlinarith [sq_nonneg (m + n - 1)]
  · nlinarith [sq_nonneg (m' + n' - 1)]
  · linarith

theorem ite_le_mul_of_divergence {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) {K : ℝ} (hK : 0 ≤ K) {s : ℝ} (hs : 0 < s) :
    (if s ≤ 2 then 2 * (s - 1) ^ 2 else K) ≤ (8 + 4 * K) * ψ s := by
  split_ifs with h
  · have := hψ1 s hs h
    nlinarith [sq_nonneg (s - 1)]
  · have := hψ2 s (not_le.1 h).le
    nlinarith

theorem integral_comp_add_div_sqrt_two {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    ∫ p, g ((√2)⁻¹ • (p.1 + p.2)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have h := measurePreserving_add_div_sqrt_two (d := d)
  refine (integral_map h.measurable.aemeasurable ?_).symm.trans ?_
  · rw [h.map_eq]
    exact hg.aestronglyMeasurable
  · rw [h.map_eq]

theorem integral_comp_sub_div_sqrt_two {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    ∫ p, g ((√2)⁻¹ • (p.1 - p.2)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have h := measurePreserving_sub_div_sqrt_two (d := d)
  refine (integral_map h.measurable.aemeasurable ?_).symm.trans ?_
  · rw [h.map_eq]
    exact hg.aestronglyMeasurable
  · rw [h.map_eq]

theorem integral_ite_divergence_le {S : EuclideanSpace ℝ (Fin d) → ℝ} (hSm : Measurable S)
    (hS : ∀ y, 0 < S y) {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (S y)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) {K : ℝ}
    (hK : 0 ≤ K) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (if S ((√2)⁻¹ • (p.1 + p.2)) ≤ 2 then 2 * (S ((√2)⁻¹ • (p.1 + p.2)) - 1) ^ 2 else K) +
        (if S ((√2)⁻¹ • (p.1 - p.2)) ≤ 2 then 2 * (S ((√2)⁻¹ • (p.1 - p.2)) - 1) ^ 2 else K))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    ∫ p, ((if S ((√2)⁻¹ • (p.1 + p.2)) ≤ 2 then 2 * (S ((√2)⁻¹ • (p.1 + p.2)) - 1) ^ 2
          else K) +
        (if S ((√2)⁻¹ • (p.1 - p.2)) ≤ 2 then 2 * (S ((√2)⁻¹ • (p.1 - p.2)) - 1) ^ 2 else K))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
    2 * ((8 + 4 * K) * ∫ y, ψ (S y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if S y ≤ 2 then 2 * (S y - 1) ^ 2 else K
    with hh
  have hhm : Measurable h :=
    Measurable.ite (measurableSet_le hSm measurable_const)
      (measurable_const.mul ((hSm.sub_const 1).pow_const 2)) measurable_const
  have hhb : ∀ y, |h y| ≤ 2 + K := by
    intro y
    simp only [hh]
    split_ifs with hy
    · have := hS y
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · rw [abs_of_nonneg hK]
      linarith
  have hhi : Integrable h γ := integrable_of_abs_le_const hhm hhb
  have hp : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√2)⁻¹ • (p.1 + p.2) := by fun_prop
  have hq : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√2)⁻¹ • (p.1 - p.2) := by fun_prop
  have i1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h ((√2)⁻¹ • (p.1 + p.2))) (γ.prod γ) :=
    integrable_of_abs_le_const (hhm.comp hp) fun p ↦ hhb _
  have i2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h ((√2)⁻¹ • (p.1 - p.2))) (γ.prod γ) :=
    integrable_of_abs_le_const (hhm.comp hq) fun p ↦ hhb _
  have e : ∫ p, (h ((√2)⁻¹ • (p.1 + p.2)) + h ((√2)⁻¹ • (p.1 - p.2))) ∂γ.prod γ =
      2 * ∫ y, h y ∂γ := by
    rw [integral_add i1 i2, integral_comp_add_div_sqrt_two hhm,
      integral_comp_sub_div_sqrt_two hhm]
    ring
  have hle : ∫ y, h y ∂γ ≤ (8 + 4 * K) * ∫ y, ψ (S y) ∂γ := by
    rw [← integral_const_mul]
    exact integral_mono hhi (hψi.const_mul _) fun y ↦ ite_le_mul_of_divergence hψ1 hψ2 hK (hS y)
  refine ⟨i1.add i2, ?_⟩
  change ∫ p, (h ((√2)⁻¹ • (p.1 + p.2)) + h ((√2)⁻¹ • (p.1 - p.2))) ∂γ.prod γ ≤ _
  rw [e]
  linarith

theorem integral_sq_sub_affineProjection_div_le {M N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMc : Continuous M) (hNc : Continuous N) (hMv : ConvexOn ℝ univ M)
    (hNv : ConvexOn ℝ univ N) (hM0 : ∀ y, 0 ≤ M y) (hN0 : ∀ y, 0 ≤ N y)
    (hS : ∀ y, 0 < M y + N y) {ψ : ℝ → ℝ}
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (M y + N y)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ y, (M y / (M y + N y) - affineProjection (fun y ↦ M y / (M y + N y)) y) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      896 * ∫ y, ψ (M y + N y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set J := ∫ y, ψ (M y + N y) ∂γ with hJ
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ M y / (M y + N y) with hqdef
  have hqc : Continuous q := hMc.div (hMc.add hNc) fun y ↦ (hS y).ne'
  have hq1 : ∀ y, |q y| ≤ 1 := by
    intro y
    rw [abs_of_nonneg (div_nonneg (hM0 y) (hS y).le)]
    exact (div_le_one (hS y)).2 (by linarith [hN0 y])
  set A : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    min (M ((√2)⁻¹ • (p.1 + p.2)) + M ((√2)⁻¹ • (p.1 - p.2))) 4 with hAdef
  set B : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    min (N ((√2)⁻¹ • (p.1 + p.2)) + N ((√2)⁻¹ • (p.1 - p.2))) 4 with hBdef
  have hAc : Continuous A := by simp only [hAdef]; fun_prop
  have hBc : Continuous B := by simp only [hBdef]; fun_prop
  have hA4 : ∀ p, |A p| ≤ 4 := fun p ↦ by
    rw [abs_of_nonneg (le_min (add_nonneg (hM0 _) (hM0 _)) (by norm_num))]
    exact min_le_right _ _
  have hB4 : ∀ p, |B p| ≤ 4 := fun p ↦ by
    rw [abs_of_nonneg (le_min (add_nonneg (hN0 _) (hN0 _)) (by norm_num))]
    exact min_le_right _ _
  set c : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ z, A (u, z) ∂γ with hcdef
  have hcm : Measurable c := (hAc.stronglyMeasurable.integral_prod_right').measurable
  have hc4 : ∀ u, |c u| ≤ 4 := fun u ↦ by
    have := norm_integral_le_of_norm_le_const (μ := γ) (C := 4) (f := fun z ↦ A (u, z))
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hA4 _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have key := integral_sq_sub_affineProjection_le hqc.measurable hq1 hcm hc4
  set Dq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    q ((√2)⁻¹ • (p.1 + p.2)) + q ((√2)⁻¹ • (p.1 - p.2)) with hDq
  have hDqc : Continuous Dq := by simp only [hDq]; fun_prop
  have hDq2 : ∀ p, |Dq p| ≤ 2 := fun p ↦
    (abs_add_le _ _).trans (by linarith [hq1 ((√2)⁻¹ • (p.1 + p.2)), hq1 ((√2)⁻¹ • (p.1 - p.2))])
  have isq : ∀ {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}, Measurable F →
      ∀ {C : ℝ}, (∀ p, |F p| ≤ C) → Integrable (fun p ↦ F p ^ 2) (γ.prod γ) := by
    intro F hF C hC
    refine integrable_of_abs_le_const (hF.pow_const 2) (C := C ^ 2) fun p ↦ ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC p) 2
  have hDA : Integrable (fun p ↦ (Dq p - A p) ^ 2) (γ.prod γ) :=
    isq (hDqc.measurable.sub hAc.measurable) (C := 2 + 4) fun p ↦
      (abs_sub _ _).trans (add_le_add (hDq2 p) (hA4 p))
  have hAcm : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      A p - c p.1 := hAc.measurable.sub (hcm.comp measurable_fst)
  have hAC : Integrable (fun p ↦ (A p - c p.1) ^ 2) (γ.prod γ) :=
    isq hAcm (C := 4 + 4) fun p ↦ (abs_sub _ _).trans (add_le_add (hA4 p) (hc4 p.1))
  have hAB : Integrable (fun p ↦ (A p + B p - 2) ^ 2) (γ.prod γ) :=
    isq ((hAc.measurable.add hBc.measurable).sub_const 2) (C := 4 + 4 + 2) fun p ↦
      (abs_sub _ _).trans (by
        rw [abs_two]
        exact add_le_add ((abs_add_le _ _).trans (add_le_add (hA4 p) (hB4 p))) le_rfl)
  have step1 : ∫ p, (Dq p - c p.1) ^ 2 ∂γ.prod γ ≤
      2 * ∫ p, (Dq p - A p) ^ 2 ∂γ.prod γ + 2 * ∫ p, (A p - c p.1) ^ 2 ∂γ.prod γ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hDA.const_mul _)
      (hAC.const_mul _)]
    refine integral_mono (isq (hDqc.measurable.sub (hcm.comp measurable_fst)) (C := 2 + 4)
      fun p ↦ (abs_sub _ _).trans (add_le_add (hDq2 p) (hc4 p.1)))
      ((hDA.const_mul _).add (hAC.const_mul _)) fun p ↦ ?_
    simp only
    nlinarith [sq_nonneg (Dq p - 2 * A p + c p.1)]
  have step2 : ∫ p, (A p - c p.1) ^ 2 ∂γ.prod γ ≤ ∫ p, (A p + B p - 2) ^ 2 ∂γ.prod γ := by
    rw [integral_prod _ hAC, integral_prod _ hAB]
    refine integral_mono hAC.integral_prod_left hAB.integral_prod_left fun u ↦ ?_
    simp only
    have hcor := rotation_correlation hMc hNc hMv hNv hM0 hN0 u
    exact integral_sq_sub_integral_le_of_correlation (C := 4)
      (hAc.measurable.comp measurable_prodMk_left) (hBc.measurable.comp measurable_prodMk_left)
      (fun z ↦ hA4 (u, z)) (fun z ↦ hB4 (u, z)) hcor 2
  have hSm : Measurable fun y ↦ M y + N y := (hMc.add hNc).measurable
  have step3 : ∫ p, (A p + B p - 2) ^ 2 ∂γ.prod γ ≤ 2 * ((8 + 4 * 36) * J) := by
    obtain ⟨hi, hle⟩ := integral_ite_divergence_le (S := fun y ↦ M y + N y) hSm hS hψ1 hψ2 hψi
      (K := 36) (by norm_num)
    exact (integral_mono hAB hi fun p ↦
      sq_min_add_min_sub_two_le (hM0 _) (hN0 _) (hM0 _) (hN0 _)).trans hle
  have step4 : ∫ p, (Dq p - A p) ^ 2 ∂γ.prod γ ≤ 2 * ((8 + 4 * 16) * J) := by
    obtain ⟨hi, hle⟩ := integral_ite_divergence_le (S := fun y ↦ M y + N y) hSm hS hψ1 hψ2 hψi
      (K := 16) (by norm_num)
    exact (integral_mono hDA hi fun p ↦
      sq_div_add_div_sub_min_le (hM0 _) (hN0 _) (hM0 _) (hN0 _) (hS _) (hS _)).trans hle
  have hfin : ∫ p, (Dq p - c p.1) ^ 2 ∂γ.prod γ ≤ 896 * J := by linarith
  exact key.trans hfin

end B0142
