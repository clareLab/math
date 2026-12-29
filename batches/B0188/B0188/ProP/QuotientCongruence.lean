module

public import B0188.ProP.BorderedRank
public import B0188.Statements.Auxiliary
public import B0183.ProP.ResidualApproximation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MatrixRepresentation IsLocalRing MonoidAlgebra Series

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c r : ℕ} (s : R) (A : Mat (completedGroupAlgebra G R) a c)

theorem normalizedCongruenceRank_eq (h : ℕ) (U : OpenNormalSubgroup G)
    [DecidableEq (GroupQuotient U)] :
    let _ := Fintype.ofFinite (GroupQuotient U)
    normalizedCongruenceRank s A h U =
      (congruenceRank s (evaluate (integralRepresentation R U) A) h : ℝ) / U.toSubgroup.index := by
  let _ := Fintype.ofFinite (GroupQuotient U)
  let M := evaluate (integralRepresentation R U) A
  have he := Submodule.span_eq (congruenceKernel s M h)
  exact congrArg (fun L : Submodule (ResidueField R) (Fin c × GroupQuotient U → ResidueField R) =>
    ((Fintype.card (Fin c × GroupQuotient U) - Module.finrank (ResidueField R) L : ℕ) : ℝ) /
      U.toSubgroup.index) he

theorem normalizedCongruenceRank_mono (U : OpenNormalSubgroup G) :
    Monotone fun h => normalizedCongruenceRank s A h U := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  intro i j hij
  change normalizedCongruenceRank s A i U ≤ normalizedCongruenceRank s A j U
  rw [normalizedCongruenceRank_eq, normalizedCongruenceRank_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (congruenceRank_mono _ _ hij))
    (Nat.cast_nonneg _)

theorem normalizedCongruenceRank_zero (U : OpenNormalSubgroup G) :
    normalizedCongruenceRank s A 0 U = 0 := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  rw [normalizedCongruenceRank_eq, congruenceRank_zero, Nat.cast_zero, zero_div]

variable (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (hm : s ∈ maximalIdeal R)

include hs hm in
theorem normalizedCongruenceRank_one (U : OpenNormalSubgroup G) :
    normalizedCongruenceRank s A 1 U = integralRank (A.map (mapCoefficients G (residue R))) U := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  let k := ResidueField R
  let f := algebraMap k (FractionRing k)
  let M := (evaluate (integralRepresentation R U) A).map (residue R)
  have he : quotientMatrix ((A.map (mapCoefficients G (residue R))).map
      (toLocalization G k)) U = M.map f := by
    refine Matrix.ext fun i j => ?_
    simp only [quotientMatrix, Matrix.of_apply, Matrix.map_apply,
      fractionEvaluation_toLocalization, coeff_mapRingHom]
    change f ((mapRingHom _ (residue R) ((A i.1 j.1).val U)).coeff _) = _
    rw [coeff_mapRingHom]
    rfl
  rw [normalizedCongruenceRank_eq, congruenceRank_one s hs hm]
  unfold integralRank normalizedRank
  suffices M.rank = quotientRank
      ((A.map (mapCoefficients G (residue R))).map (toLocalization G k)) U from congrArg
    (fun n : ℕ => (n : ℝ) / U.toSubgroup.index) this
  change M.rank = (quotientMatrix _ U).rank
  rw [he]
  exact le_antisymm (rank_map_le_of_injective (RingHom.id _) f f.injective M)
    (rank_map_le_of_injective f (RingHom.id _) Function.injective_id M)

variable [IsDomain R] (hn : s ≠ 0) (D : Mat (completedGroupAlgebra G R) a c)
  (P : Mat (completedGroupAlgebra G R) a r) (Q : Mat (completedGroupAlgebra G R) r c)
  (hA : ∀ i j, A i j = algebraMap R _ s * D i j + (P * Q) i j)

include hs hm hn hA in
theorem normalizedCongruenceRank_border {h : ℕ} (hh : 0 < h) (U : OpenNormalSubgroup G) :
    let B := border (algebraMap R _ s) D P Q
    normalizedCongruenceRank s A (h + 1) U + 2 * normalizedCongruenceRank s A 1 U ≤
        normalizedCongruenceRank s B h U + r ∧
      normalizedCongruenceRank s B h U + normalizedCongruenceRank s A 1 U ≤
        normalizedCongruenceRank s A (h + 1) U + 2 * r := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  let φ := integralRepresentation R U
  have he := integralRepresentation_scalar U s
  intro B
  rw [normalizedCongruenceRank_eq, normalizedCongruenceRank_eq, normalizedCongruenceRank_eq,
    ← congruenceRank_submatrix s (evaluate φ B) (borderEquiv a r _) (borderEquiv c r _),
    evaluate_border φ he, evaluate_eq φ he D P Q hA]
  have hl := congruenceRank_border s (evaluate φ D) (evaluate φ P) (evaluate φ Q) hs hm hn hh
  have hc : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hp : (0 : ℝ) < U.toSubgroup.index := by rw [hc]; exact_mod_cast Fintype.card_pos
  constructor
  · rw [← mul_div_assoc, ← add_div, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', hc]
    have hi := hl.1
    rw [Fintype.card_prod, Fintype.card_fin] at hi
    exact_mod_cast hi
  · rw [← add_div, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', hc]
    have hi := hl.2
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc] at hi
    exact_mod_cast hi

end B0188
