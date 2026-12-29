module

public import B0188.ProP.MagnusCocycle

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra B0176.Series B0183.Series

universe u v w

variable {X : Type w} {R : Type u} [CommRing R]

theorem rightQuotient_mul_letter [DecidableEq X] (x y : X) (F : Series R X) :
    rightQuotient x (F * letter y) = if x = y then F else 0 := by
  have he : rightQuotient x (letter y : Series R X) = if x = y then 1 else 0 := by
    ext w
    cases w with
    | nil =>
      by_cases h : x = y <;> simp [coeff_rightQuotient, letter, B0176.Series.coeff_one, h, Ne.symm]
    | cons z w =>
      split <;> simp [coeff_rightQuotient, letter, B0176.Series.coeff_one]
  rw [rightQuotient_mul, he, show (letter (B := R) y).coeff [] = 0 by simp [letter]]
  have hz : (C 0 : Series R X) = 0 := by ext w; simp [C]
  split <;> simp [hz]

theorem coeff_sum_rightQuotient (F : Series R X) (J : Finset X)
    (w : List X) (hw : ∀ x ∈ w, x ∈ J) :
    (C (F.coeff []) + ∑ x ∈ J, rightQuotient x F * letter x).coeff w = F.coeff w := by
  classical
  rw [B0176.Series.coeff_add, B0176.Series.coeff_sum]
  rcases List.eq_nil_or_concat' w with rfl | ⟨l, y, rfl⟩
  · simp [B0176.Series.coeff_mul, letter, coeff_C]
  · have hy : y ∈ J := hw y (by simp)
    rw [Finset.sum_eq_single_of_mem y hy]
    · rw [← coeff_rightQuotient y (_ * letter y), rightQuotient_mul_letter, ite_eq_left rfl]
      simp [coeff_rightQuotient, coeff_C]
    · intro z _ h
      rw [← coeff_rightQuotient, rightQuotient_mul_letter, ite_eq_right (Ne.symm h),
        B0176.Series.coeff_zero]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] (hp : (p : R) ∈ (⊥ : Ideal R))
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X) (U : OpenNormalSubgroup G)

theorem quotientSeriesEval_rightQuotient (F : Series R X) (J : Finset X)
    (hj : ∀ x, b.generators x ∉ U → x ∈ J) :
    quotientSeriesEval ⊥ hp hG b U F = algebraMap R _ (F.coeff []) +
      ∑ x ∈ J, quotientSeriesEval ⊥ hp hG b U (rightQuotient x F) *
        (single (QuotientGroup.mk' U.toSubgroup (b.generators x)) 1 - 1) := by
  let B := C (F.coeff []) + ∑ x ∈ J, rightQuotient x F * letter x
  have he : quotientSeriesEval ⊥ hp hG b U (F - B) ∈ adicLevel (⊥ : Ideal R) 1 := by
    apply quotientSeriesEval_mem_adicLevel
    intro m _ w hw
    have hh : ∀ x ∈ w, x ∈ J := by
      intro x hx
      have h : x ∈ (b.converges U).toFinset := (mem_words.mp hw).2 x hx
      rw [Set.Finite.mem_toFinset] at h
      exact hj x h
    rw [B0176.Series.coeff_sub, show B.coeff w = _ from coeff_sum_rightQuotient F J w hh, sub_self]
    exact zero_mem _
  have he' : quotientSeriesEval ⊥ hp hG b U F = quotientSeriesEval ⊥ hp hG b U B := by
    simpa [adicLevel, map_sub, sub_eq_zero] using he
  rw [he']
  simp only [B, map_add, quotientSeriesEval_C, map_sum, map_mul, quotientSeriesEval_letter]
  rfl

theorem magnusCocycle_sum (g : G) (J : Finset X) (hj : ∀ x, b.generators x ∉ U → x ∈ J) :
    single (QuotientGroup.mk' U.toSubgroup g) (1 : R) = 1 +
      ∑ x ∈ J, magnusCocycle ⊥ hp hG b U x g *
        (single (QuotientGroup.mk' U.toSubgroup (b.generators x)) 1 - 1) := by
  have he := quotientSeriesEval_rightQuotient hp hG b U (magnus ⊥ hp hG b g) J hj
  rw [magnus_constant, map_one, ← quotientEvaluation_basisEvaluation] at he
  change quotientEvaluation R U (basisEvaluation ⊥ hp hG b
    (magnusExpansion ⊥ hp hG b (groupElement R g))) = _ at he
  rw [basisEvaluation_magnusExpansion] at he
  exact he

end B0188
