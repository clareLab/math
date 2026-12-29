module

public import B0188.ProP.CyclicColumn
public import B0188.ProP.FoxQuotient

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Module LinearMap Matrix

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] {H : Type w} [Group H]
  {a b : ℕ}

def matrixColumns (A : Mat (MonoidAlgebra k C) a b) :
    (Fin b → MonoidAlgebra k C) →ₗ[k] Fin a → MonoidAlgebra k C :=
  LinearMap.pi fun i => ∑ j, LinearMap.mulLeft k (A i j) ∘ₗ LinearMap.proj j

theorem matrixColumns_apply (A : Mat (MonoidAlgebra k C) a b)
    (x : Fin b → MonoidAlgebra k C) (i : Fin a) :
    matrixColumns A x i = ∑ j, A i j * x j := by
  simp [matrixColumns]

theorem mul_mem_matrixColumns (A : Mat (MonoidAlgebra k C) a b)
    (x : Fin a → MonoidAlgebra k C) (hx : x ∈ range (matrixColumns A))
    (z : MonoidAlgebra k C) : (fun i => x i * z) ∈ range (matrixColumns A) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨fun j => y j * z, funext fun i => ?_⟩
  simp only [matrixColumns_apply, Finset.sum_mul, mul_assoc]

def columnCoordinates (k : Type u) [Field k] (C : Type v) [Group C] [Fintype C] (a : ℕ) :
    (Fin a → MonoidAlgebra k C) ≃ₗ[k] (Fin a × C → k) where
  toFun x i := (x i.1).coeff i.2
  invFun v i := ofCoeff (Finsupp.equivFunOnFinite.symm fun g => v (i, g))
  left_inv _ := funext fun _ => coeff_injective (Finsupp.ext fun _ => rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_matrixColumns [Fintype C] (A : Mat (MonoidAlgebra k C) a b) :
    finrank k (range (matrixColumns A)) = (regularMatrix A).rank := by
  let L := columnCoordinates k C a
  let T := columnCoordinates k C b
  have he (x : Fin b → MonoidAlgebra k C) :
      L (matrixColumns A x) = (regularMatrix A).mulVecLin (T x) := by
    funext ⟨i, g⟩
    change (matrixColumns A x i).coeff g = _
    rw [matrixColumns_apply, coeff_sum, Finsupp.finsetSum_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
    rfl
  let e : range (matrixColumns A) →ₗ[k] range (regularMatrix A).mulVecLin :=
    (L.toLinearMap ∘ₗ (range (matrixColumns A)).subtype).codRestrict _ (by
      rintro ⟨_, x, rfl⟩
      exact ⟨T x, (he x).symm⟩)
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (L.injective
    (congrArg (fun z : range (regularMatrix A).mulVecLin => z.val) h))
  have hs : Function.Surjective e := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, rfl⟩ := T.surjective x
    exact ⟨⟨_, mem_range_self (matrixColumns A) y⟩, Subtype.ext (he y)⟩
  exact (LinearEquiv.ofBijective e ⟨hi, hs⟩).finrank_eq

theorem modelMap_leftRepresentation [Fintype C] (f : C →* H) (A : Mat (MonoidAlgebra k C) a b) :
    modelMap (leftRepresentation ((MonoidAlgebra.of k H).comp f) k) A =
      matrixColumns (A.map (mapDomainAlgHom k k f)) := by
  apply LinearMap.ext
  intro x
  funext i
  rw [modelMap_apply, matrixColumns_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply]
  conv_rhs => rw [eq_sum_univ_smul_single (A i j)]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, mapDomainAlgHom_apply,
    mapDomain_single]
  rfl

end B0188
