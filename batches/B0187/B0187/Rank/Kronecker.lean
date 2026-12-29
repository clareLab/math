module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

namespace B0187

open Module LinearMap TensorProduct
open scoped Kronecker

variable {k : Type*} [Field k]

section Linear

variable {V U V' U' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup V'] [Module k V'] [AddCommGroup U'] [Module k U']

theorem finrank_range_tensorMap [FiniteDimensional k V'] [FiniteDimensional k U']
    (f : V →ₗ[k] V') (g : U →ₗ[k] U') :
    finrank k (range (TensorProduct.map f g)) = finrank k (range f) * finrank k (range g) := by
  have h₁ : (range f).subtype ∘ₗ f.rangeRestrict = f := LinearMap.ext fun _ => rfl
  have h₂ : (range g).subtype ∘ₗ g.rangeRestrict = g := LinearMap.ext fun _ => rfl
  have h : TensorProduct.map f g =
      TensorProduct.map (range f).subtype (range g).subtype ∘ₗ
        TensorProduct.map f.rangeRestrict g.rangeRestrict := by
    rw [← TensorProduct.map_comp, h₁, h₂]
  rw [h, range_comp_of_range_eq_top _ (range_eq_top.mpr
      (TensorProduct.map_surjective f.surjective_rangeRestrict g.surjective_rangeRestrict)),
    finrank_range_of_inj (TensorProduct.map_injective_of_flat_flat _ _
      (range f).injective_subtype (range g).injective_subtype),
    Module.finrank_tensorProduct]

variable [FiniteDimensional k V] [FiniteDimensional k U]

theorem finrank_range_tensorMap_sub_id (Q : V →ₗ[k] V) (B : U →ₗ[k] U) :
    finrank k (range (Q - LinearMap.id)) *
        (finrank k U - finrank k (range (B - LinearMap.id))) +
      (finrank k V - 2 * finrank k (range (Q - LinearMap.id))) *
        finrank k (range (B - LinearMap.id)) ≤
    finrank k (range (TensorProduct.map Q B - LinearMap.id)) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (range (Q - LinearMap.id))
  have hS₁ : range (TensorProduct.map (Q - LinearMap.id) (ker (B - LinearMap.id)).subtype) ≤
      range (TensorProduct.map Q B - LinearMap.id) := by
    have : TensorProduct.map (Q - LinearMap.id) (ker (B - LinearMap.id)).subtype =
        (TensorProduct.map Q B - LinearMap.id) ∘ₗ
          TensorProduct.map LinearMap.id (ker (B - LinearMap.id)).subtype := by
      refine TensorProduct.ext' fun x y => ?_
      have hy : B y = y := by
        have h := y.2
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
      simp [hy, TensorProduct.sub_tmul]
    rw [this]
    exact range_comp_le_range _ _
  have hS₂ : range (TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype (B - LinearMap.id)) ≤
      range (TensorProduct.map Q B - LinearMap.id) := by
    have : TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype (B - LinearMap.id) =
        (TensorProduct.map Q B - LinearMap.id) ∘ₗ
          TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype LinearMap.id := by
      refine TensorProduct.ext' fun x y => ?_
      have hx : Q x = x := by
        have h := (Submodule.mem_inf.mp x.2).2
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
      simp [hx, TensorProduct.tmul_sub]
    rw [this]
    exact range_comp_le_range _ _
  have hP₁ : C.projection (range (Q - LinearMap.id)) hC.symm ∘ₗ (Q - LinearMap.id) = 0 := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    exact (Submodule.projection_apply_eq_zero_iff hC.symm).mpr (mem_range_self _ v)
  have hP₂ : C.projection (range (Q - LinearMap.id)) hC.symm ∘ₗ
      (C ⊓ ker (Q - LinearMap.id)).subtype = (C ⊓ ker (Q - LinearMap.id)).subtype := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply]
    exact Submodule.projection_apply_of_mem_left hC.symm (Submodule.mem_inf.mp w.2).1
  have hdisj : range (TensorProduct.map (Q - LinearMap.id) (ker (B - LinearMap.id)).subtype) ⊓
      range (TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype (B - LinearMap.id)) = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    obtain ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩ := ht
    have h₁ : TensorProduct.map (C.projection (range (Q - LinearMap.id)) hC.symm) LinearMap.id
        (TensorProduct.map (Q - LinearMap.id) (ker (B - LinearMap.id)).subtype x) = 0 := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hP₁, LinearMap.id_comp]
      simp
    have h₂ : TensorProduct.map (C.projection (range (Q - LinearMap.id)) hC.symm) LinearMap.id
        (TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype (B - LinearMap.id) y) =
          TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype (B - LinearMap.id) y := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hP₂, LinearMap.id_comp]
    rw [hy] at h₂
    rw [Submodule.mem_bot, ← h₂, h₁]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (range (TensorProduct.map (Q - LinearMap.id) (ker (B - LinearMap.id)).subtype))
    (range (TensorProduct.map (C ⊓ ker (Q - LinearMap.id)).subtype (B - LinearMap.id)))
  rw [hdisj, finrank_bot, add_zero, finrank_range_tensorMap, finrank_range_tensorMap,
    Submodule.range_subtype, Submodule.range_subtype] at hsum
  have hle := Submodule.finrank_mono (sup_le hS₁ hS₂)
  have hB := finrank_range_add_finrank_ker (B - LinearMap.id)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq C (ker (Q - LinearMap.id))
  have h₂ := Submodule.finrank_add_eq_of_isCompl hC
  have h₃ := finrank_range_add_finrank_ker (Q - LinearMap.id)
  have h₄ := Submodule.finrank_le (C ⊔ ker (Q - LinearMap.id))
  have hW : finrank k V - 2 * finrank k (range (Q - LinearMap.id)) ≤
      finrank k ↥(C ⊓ ker (Q - LinearMap.id)) := by omega
  have hK : finrank k ↥(ker (B - LinearMap.id)) =
      finrank k U - finrank k (range (B - LinearMap.id)) := by omega
  rw [hK] at hsum
  calc _ ≤ finrank k (range (Q - LinearMap.id)) *
          (finrank k U - finrank k (range (B - LinearMap.id))) +
        finrank k ↥(C ⊓ ker (Q - LinearMap.id)) * finrank k (range (B - LinearMap.id)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) _
    _ = _ := hsum.symm
    _ ≤ _ := hle

end Linear

section Matrices

open Matrix

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

omit [DecidableEq m] [DecidableEq p] [DecidableEq q] in
theorem rank_eq_finrank_range_toLin' (A : Matrix m n k) :
    A.rank = finrank k (range (toLin (Pi.basisFun k n) (Pi.basisFun k m) A)) :=
  rank_eq_finrank_range_toLin A (Pi.basisFun k m) (Pi.basisFun k n)

omit [DecidableEq m] [DecidableEq p] in
theorem rank_kronecker (A : Matrix m n k) (B : Matrix p q k) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  rw [rank_eq_finrank_range_toLin (A ⊗ₖ B) ((Pi.basisFun k m).tensorProduct (Pi.basisFun k p))
    ((Pi.basisFun k n).tensorProduct (Pi.basisFun k q)), toLin_kronecker,
    finrank_range_tensorMap, ← rank_eq_finrank_range_toLin', ← rank_eq_finrank_range_toLin']

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem rank_add_le (A B : Matrix m n k) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  calc finrank k (range (A.mulVecLin + B.mulVecLin))
      ≤ finrank k ↥(range A.mulVecLin ⊔ range B.mulVecLin) :=
        Submodule.finrank_mono (range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

omit [DecidableEq m] [DecidableEq p] in
theorem rank_kronecker_le (A : Matrix m n k) (B : Matrix p q k) :
    (A ⊗ₖ B).rank ≤ A.rank * Fintype.card p := by
  rw [rank_kronecker]
  exact Nat.mul_le_mul_left _ (rank_le_card_height B)

omit [DecidableEq m] [DecidableEq p] in
theorem rank_kronecker_le' (A : Matrix m n k) (B : Matrix p q k) :
    (A ⊗ₖ B).rank ≤ Fintype.card m * B.rank := by
  rw [rank_kronecker]
  exact Nat.mul_le_mul_right _ (rank_le_card_height A)

theorem rank_kronecker_sub_one (Q : Matrix m m k) (B : Matrix p p k) :
    (Q - 1).rank * (Fintype.card p - (B - 1).rank) +
      (Fintype.card m - 2 * (Q - 1).rank) * (B - 1).rank ≤ (Q ⊗ₖ B - 1).rank := by
  have hQ : toLin (Pi.basisFun k m) (Pi.basisFun k m) (Q - 1) =
      toLin (Pi.basisFun k m) (Pi.basisFun k m) Q - LinearMap.id := by
    rw [map_sub, toLin_one]
  have hB : toLin (Pi.basisFun k p) (Pi.basisFun k p) (B - 1) =
      toLin (Pi.basisFun k p) (Pi.basisFun k p) B - LinearMap.id := by
    rw [map_sub, toLin_one]
  have hN : toLin ((Pi.basisFun k m).tensorProduct (Pi.basisFun k p))
      ((Pi.basisFun k m).tensorProduct (Pi.basisFun k p)) (Q ⊗ₖ B - 1) =
      TensorProduct.map (toLin (Pi.basisFun k m) (Pi.basisFun k m) Q)
        (toLin (Pi.basisFun k p) (Pi.basisFun k p) B) - LinearMap.id := by
    rw [map_sub, toLin_one, toLin_kronecker]
  have h := finrank_range_tensorMap_sub_id (toLin (Pi.basisFun k m) (Pi.basisFun k m) Q)
    (toLin (Pi.basisFun k p) (Pi.basisFun k p) B)
  rw [← hQ, ← hB, ← hN, ← rank_eq_finrank_range_toLin', ← rank_eq_finrank_range_toLin',
    ← rank_eq_finrank_range_toLin, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h
  exact h

end Matrices

end B0187
