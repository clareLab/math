module

public import B0194.Rank.ModelCoefficient
public import B0194.Rank.EquivalentModels

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D) {m n N : ℕ}

theorem twistedModel_groupMatrix (T : Finset G) (A : G → Mat k m n) (σ : G → Mat k N N) :
    twistedModel φ σ (groupMatrix A T) = twistedDivisionSum φ T A σ := by
  rw [← modelExpansion_map]
  apply Matrix.ext
  intro p q
  simp only [Matrix.map_apply, modelExpansion, groupMatrix, twistedDivisionSum]
  induction T using Finset.induction_on with
  | empty => simp [modelBlock_zero]
  | @insert g T hg ih =>
    rw [Finset.sum_insert hg, Finset.sum_insert hg, modelBlock_add, Matrix.add_apply, map_add,
      ih, modelBlock_single]
    rfl

theorem groupMatrix_map (T : Finset G) (A : G → Mat k m n) :
    (groupMatrix A T).map φ = divisionSum φ T A := by
  ext i j
  simp [groupMatrix, divisionSum]

theorem rank_factorization_bound {R : Type*} [Ring R] (s : SylvesterRank R) {r : ℕ}
    (X : Mat R m r) (Y : Mat R r n) : s.rank (X * Y) ≤ r :=
  (s.rank_mul_le_left X Y).trans (s.rank_le_width X)

theorem rowRank_factorization_bound {r : ℕ} (X : Mat D m r) (Y : Mat D r n) :
    rowRank (X * Y) ≤ r := by
  refine (rowRank_mul_le _ _).1.trans ?_
  simpa only [rowRank, Module.finrank_pi, Fintype.card_fin] using
    (Submodule.span D (Set.range X)).finrank_le

end B0194
