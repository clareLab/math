module

public import B0194.Rank.CyclicRepresentation

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D C : Type*} [Group G] [DivisionRing E] [DivisionRing D] [Group C] [Fintype C]
  (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  (b : Multiplicative ℤ →* C) {m n l s : ℕ} (T : Finset H) (A : H → Mat E m n)
  (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C)

omit [Fintype C] in
theorem cyclicExpansion_map :
    (cyclicExpansion χ b T A e f).map φ = (cyclicMatrix φ χ id T A b).submatrix e f := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, cyclicExpansion, map_sum, Matrix.submatrix_apply, cyclicMatrix,
    id_eq, apply_ite φ, map_zero]

theorem representationMatrix_cyclic :
    representationMatrix (cyclicRepresentation φ χ b) (groupMatrix A T) =
      cyclicMatrix φ χ id T A b := by
  refine Matrix.ext fun i j => ?_
  simp only [representationMatrix, groupMatrix, map_sum, Matrix.sum_apply,
    cyclicRepresentation_single, cyclicMatrix, id_eq]

theorem IsHughesFree.cyclicInvariant (hf : IsHughesFree E G D φ)
    (hg : H.FG) (hc : Function.Surjective χ) :
    CyclicInvariant ((divisionRank D).comap φ) χ := by
  intro B _ _ t S a c M i j p q
  rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, SylvesterRank.rank_eq_rowRank,
    SylvesterRank.rank_eq_rowRank, cyclicExpansion_map, rowRank_submatrix_equiv,
    rowRank_cyclicMatrix φ χ id S M t hf hg hc, Nat.cast_mul]
  have he : (subgroupSum S M).map φ = characterMatrix φ id S M := by
    refine Matrix.ext fun _ _ => ?_
    simp only [Matrix.map_apply, subgroupSum, map_sum, characterMatrix, id_eq]
  rw [he]

def matrixRank (D C : Type*) [DivisionRing D] [Fintype C] [Nonempty C] [DecidableEq C] :
    SylvesterRank (Matrix C C D) :=
  representationRank (RingHom.id _)

def subgroupRepresentation : MonoidAlgebra E H →+* D :=
  φ.comp (mapDomainRingHom E H.subtype)

theorem subgroupRepresentation_single (g : H) (a : E) :
    subgroupRepresentation φ (single g a) = φ (single g.val a) := by
  simp [subgroupRepresentation]

theorem CyclicInvariant.matrixRank_eq {B : Type} [Group B] [Fintype B]
    {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ i j (X : Mat (MonoidAlgebra E G) i j), r.rank X = rowRank (X.map φ))
    (h : CyclicInvariant r χ) (t : Multiplicative ℤ →* B)
    (a c : ℕ) (X : Mat (MonoidAlgebra E H) a c) :
    (matrixRank D B).rank (X.map (cyclicRepresentation φ χ t)) =
      rowRank (X.map (subgroupRepresentation φ)) := by
  obtain ⟨S, M, rfl⟩ := exists_groupMatrix X
  have hh := h B t S a c M _ _ (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  rw [hr, hr, cyclicExpansion_map, rowRank_submatrix_equiv, subgroupSum_eq] at hh
  change (rowRank (representationMatrix (cyclicRepresentation φ χ t) (groupMatrix M S)) : ℝ) /
    Fintype.card B = _
  rw [representationMatrix_cyclic, hh, mul_div_cancel_left₀]
  · rfl
  · exact_mod_cast Fintype.card_ne_zero

end B0194
