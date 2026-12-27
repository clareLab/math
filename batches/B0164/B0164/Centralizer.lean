module

public import B0164.Weight
public import B0099.Jordan.WeightSpaces
public import B0099.Rank.Graded

@[expose] public section

namespace B0164

open B0099

variable {r q : ℕ} {F : Type*} [Field F] {C : Matrix (JordanBasis r q) (JordanBasis r q) F}

theorem vanishesBelow_weightPreservingMatrix_sub
    (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) :
    VanishesBelow (refinedWeight : JordanBasis r q → ℤ) 0 (weightPreservingMatrix r q F - C) := by
  intro x y h
  by_contra hne
  rcases weightPreservingMatrix_sub_ne_zero hC hne with h1 | ⟨-, h1, h2⟩ | ⟨h1, h2, -⟩
  · have := refinedWeight_lt_of_weight_lt h1
    omega
  · have := refinedWeight_sub_of_weight_eq h1
    split_ifs at this <;> omega
  · have := refinedWeight_eq_of_eq h1 h2
    omega

theorem homogeneousComponent_apply_of_neg {x y : JordanBasis r q}
    (h : refinedWeight x = refinedWeight y) (hx : weight x < 0) :
    homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C) x y = -C x y := by
  obtain ⟨h1, h2, -⟩ := weight_eq_of_refinedWeight_eq h
  rw [homogeneousComponent_apply, ite_eq_left (by omega), Matrix.sub_apply]
  have e : weightPreservingMatrix r q F x y = 0 := by
    rw [weightPreservingMatrix_apply]
    split_ifs <;> first | rfl | omega
  rw [e, zero_sub]

theorem homogeneousComponent_apply_of_nonneg {x y : JordanBasis r q}
    (h : refinedWeight x = refinedWeight y) (hx : ¬weight x < 0) :
    homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C) x y =
      (if x.1.1 = y.1.1 then -1 else 0) - C x y := by
  obtain ⟨h1, h2, -⟩ := weight_eq_of_refinedWeight_eq h
  rw [homogeneousComponent_apply, ite_eq_left (by omega), Matrix.sub_apply,
    weightPreservingMatrix_apply]
  by_cases hc : x.1.1 = y.1.1
  · rw [ite_eq_left (And.intro hc h1), ite_eq_right hx, ite_eq_left (le_of_eq h2), ite_eq_left hc]
  · rw [ite_eq_right (show ¬(x.1.1 = y.1.1 ∧ weight x = weight y) from fun h => hc h.1),
      ite_eq_right hc]

theorem homogeneousComponent_apply_of_ne {x y : JordanBasis r q}
    (h : refinedWeight x ≠ refinedWeight y) :
    homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C) x y = 0 := by
  rw [homogeneousComponent_apply, ite_eq_right (by rwa [add_zero])]

theorem apply_reflection_of_commute (hC : jordanMatrix r q F * C = C * jordanMatrix r q F)
    {x y : JordanBasis r q} (h : refinedWeight x = refinedWeight y) :
    C (reflection x) (reflection y) = C x y := by
  obtain ⟨-, h2, h3⟩ := weight_eq_of_refinedWeight_eq h
  have hx := x.2
  have hy := y.2
  obtain ⟨-, c2, c3⟩ := reflection_coord x
  obtain ⟨-, d2, d3⟩ := reflection_coord y
  have g1 := eq_of_commute_of_position hC _ x y
    (basisIndex x.1.1 x.1.2.1.val 0 x.1.2.1.isLt (by omega))
    (basisIndex y.1.1 y.1.2.1.val 0 y.1.2.1.isLt (by omega)) rfl h3.symm h2 rfl rfl rfl rfl rfl rfl
  have g2 := eq_of_commute_of_position hC _ (reflection x) (reflection y)
    (basisIndex x.1.1 x.1.2.1.val 0 x.1.2.1.isLt (by omega))
    (basisIndex y.1.1 y.1.2.1.val 0 y.1.2.1.isLt (by omega)) rfl (by omega) (by omega) rfl rfl rfl
    rfl rfl rfl
  rw [g1, g2]

theorem not_decide_weight_reflection (x : JordanBasis r q) :
    (!decide (weight (reflection x) < 0)) = decide (weight x < 0) := by
  rw [weight_reflection]
  by_cases h : weight x < 0
  · rw [decide_eq_false (by omega), decide_eq_true h]
    rfl
  · rw [decide_eq_true (by omega), decide_eq_false h]
    rfl

theorem card_negativeWeight_le_rank_sub (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) :
    Fintype.card {x : JordanBasis r q // weight x < 0} ≤
      (weightPreservingMatrix r q F - C).rank := by
  have hED := rank_homogeneousComponent_le (vanishesBelow_weightPreservingMatrix_sub hC)
  have hsplit := rank_projection_add_rank_projection_le (fun x => decide (weight x < 0))
    (fun x => decide (weight x < 0))
    (homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C)) fun x y hx hy => by
      simp only [decide_eq_true_eq] at hx
      simp only [decide_eq_false_iff_not] at hy
      refine homogeneousComponent_apply_of_ne fun h => ?_
      have := (weight_eq_of_refinedWeight_eq h).1
      omega
  have hproj : coordinateProjection F (fun x => decide (weight x < 0))
        * homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C)
        * coordinateProjection F (fun x => decide (weight x < 0)) +
      -((coordinateProjection F (fun x => !decide (weight x < 0))
        * homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C)
        * coordinateProjection F fun x => !decide (weight x < 0)).submatrix reflectionEquiv
          reflectionEquiv) = coordinateProjection F fun x => decide (weight x < 0) := by
    ext x y
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply, reflectionEquiv_apply,
      reflectionEquiv_apply, coordinateProjection_mul_mul_apply,
      coordinateProjection_mul_mul_apply, not_decide_weight_reflection,
      not_decide_weight_reflection, coordinateProjection, Matrix.diagonal_apply]
    simp only [decide_eq_true_eq]
    by_cases hxy : weight x < 0 ∧ weight y < 0
    · rw [ite_eq_left hxy, ite_eq_left hxy]
      by_cases hW : refinedWeight x = refinedWeight y
      · obtain ⟨h1, h2, h3⟩ := weight_eq_of_refinedWeight_eq hW
        have hrx : ¬weight (reflection x) < 0 := by
          rw [weight_reflection]
          omega
        have hW' : refinedWeight (reflection x) = refinedWeight (reflection y) :=
          refinedWeight_eq_of_eq (by rw [weight_reflection, weight_reflection, h1]) h2
        rw [homogeneousComponent_apply_of_neg hW hxy.1,
          homogeneousComponent_apply_of_nonneg hW' hrx, apply_reflection_of_commute hC hW,
          ite_eq_left hxy.1]
        by_cases hc : x.1.1 = y.1.1
        · have e : x = y := jordanBasis_ext_iff.mpr ⟨hc, h2, h3⟩
          have hc' : (reflection x).1.1 = (reflection y).1.1 := hc
          rw [ite_eq_left hc', ite_eq_left e]
          ring
        · have e : x ≠ y := fun e => hc (by rw [e])
          have hc' : ¬(reflection x).1.1 = (reflection y).1.1 := hc
          rw [ite_eq_right hc', ite_eq_right e]
          ring
      · have hW' : refinedWeight (reflection x) ≠ refinedWeight (reflection y) :=
          fun h => hW (refinedWeight_eq_of_reflection h)
        have e : x ≠ y := fun e => hW (by rw [e])
        rw [homogeneousComponent_apply_of_ne hW, homogeneousComponent_apply_of_ne hW',
          ite_eq_right e]
        ring
    · rw [ite_eq_right hxy, ite_eq_right hxy]
      by_cases e : x = y
      · subst e
        rw [ite_eq_left rfl, ite_eq_right (show ¬weight x < 0 from fun h => hxy ⟨h, h⟩)]
        ring
      · rw [ite_eq_right e]
        ring
  have hP := B0044.card_le_rank_of_cols (κ := {x : JordanBasis r q // weight x < 0})
    (coordinateProjection F fun x => decide (weight x < 0)) Subtype.val Subtype.val (fun _ => 1)
    Subtype.val_injective (fun _ => one_ne_zero) fun t i => by
      rw [coordinateProjection, Matrix.diagonal_apply]
      by_cases e : i = t.1
      · subst e
        simp [t.2]
      · rw [ite_eq_right e, ite_eq_right e]
  have hadd := B0044.rank_add_le
    (coordinateProjection F (fun x => decide (weight x < 0))
      * homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C)
      * coordinateProjection F (fun x => decide (weight x < 0)))
    (-((coordinateProjection F (fun x => !decide (weight x < 0))
      * homogeneousComponent refinedWeight 0 (weightPreservingMatrix r q F - C)
      * coordinateProjection F fun x => !decide (weight x < 0)).submatrix reflectionEquiv
        reflectionEquiv))
  rw [hproj, rank_neg, Matrix.rank_submatrix] at hadd
  omega

end B0164
