module

public import B0183.Series.FiniteAction
public import B0183.Series.MatrixEvaluation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module Matrix
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X)

def matrix : Series k X →+* Mat k P.dim P.dim :=
  (LinearMap.toMatrixAlgEquiv (finBasis k P.V)).toRingEquiv.toRingHom.comp P.action

theorem matrix_C (s : k) : P.matrix (C s) = s • 1 := by
  have he : P.action (C s) = s • (1 : Module.End k P.V) :=
    LinearMap.ext fun z => P.scalar s z
  change LinearMap.toMatrixAlgEquiv (finBasis k P.V) (P.action (C s)) = _
  rw [he, map_smul, map_one]

theorem matrix_vanish (f : Series k X)
    (hf : ∀ w : List X, w.length < P.length → f.coeff w = 0) : P.matrix f = 0 := by
  rw [matrix, RingHom.comp_apply, P.vanish f hf, map_zero]

theorem rank_le_matrix {a c : ℕ} (A : Mat (Series k X) a c) :
    P.rank A ≤ (matrixEvaluation P.matrix A).rank := by
  let b := finBasis k P.V
  let L : (Fin a → P.V) →ₗ[k] (Fin a × Fin P.dim → k) :=
    LinearMap.pi fun p => b.coord p.2 ∘ₗ LinearMap.proj p.1
  have hi : Function.Injective L := by
    intro x y he
    funext i
    exact b.repr.injective (Finsupp.ext fun j => congrFun he (i, j))
  let S := range (operatorMatrixMap (A.map P.action))
  have h : S.map L ≤ range (matrixEvaluation P.matrix A).mulVecLin := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨fun p => b.repr (z p.1) p.2, funext fun p => ?_⟩
    change (matrixEvaluation P.matrix A *ᵥ (fun p => b.repr (z p.1) p.2)) p =
      b.coord p.2 (operatorMatrixMap (A.map P.action) z p.1)
    rw [operatorMatrixMap_apply, map_sum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrFun (LinearMap.toMatrix_mulVec_repr b b (P.action (A p.1 j)) (z j)) p.2
  exact le_trans (LinearMap.finrank_le_finrank_of_injective
    (f := L.domRestrict S |>.codRestrict (S.map L) (fun x => ⟨x, x.property, rfl⟩))
    (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)))) (Submodule.finrank_mono h)

end B0183.Series.FiniteAction
