module

public import B0073.Code.Duality
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace B0073

open Finset Matrix

theorem nonempty_adjoin_ringHom_complex {K : Type*} [Field K] [CharZero K] (s : Set K)
    (hs : s.Finite) : Nonempty (Algebra.adjoin ℚ s →+* ℂ) := by
  have : Algebra.FiniteType ℚ (Algebra.adjoin ℚ s) := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Algebra.adjoin ℚ s)
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType ℚ (Algebra.adjoin ℚ s ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m)
      Ideal.Quotient.mk_surjective
  have : Module.Finite ℚ (Algebra.adjoin ℚ s ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing ℚ _
  exact ⟨(IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Algebra.adjoin ℚ s ⧸ m)).toRingHom.comp
    (Ideal.Quotient.mk m)⟩

namespace Network

variable (N : Network) {J : Type*} [Fintype J] [DecidableEq J] (owner : J → N.S)

theorem flowFamily_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {T : ℕ}
    (edge : Fin T → N.E) (fwd : Fin T → Bool) (Y X : Matrix (Fin T) J R) (a : N.E ⊕ N.S) :
    f.mapMatrix (N.flowFamily owner edge (orientationSign R fwd) Y X a) =
      N.flowFamily owner edge (orientationSign R' fwd) (Y.map f) (X.map f) a := by
  cases a with
  | inl e =>
    have hd : (diagonal fun i => if edge i = e then orientationSign R fwd i else 0).map f =
        diagonal fun i => if edge i = e then orientationSign R' fwd i else 0 := by
      rw [diagonal_map (map_zero f)]
      congr 1
      funext i
      by_cases h : edge i = e
      · by_cases hf : fwd i <;> simp [h, hf, orientationSign]
      · simp [h]
    simp only [flowFamily, map_neg, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hd]
  | inr s =>
    simp only [flowFamily, RingHom.mapMatrix_apply, diagonal_map (map_zero f)]
    congr 1
    funext j
    split_ifs <;> simp

theorem exists_complex_circulation {K : Type*} [Field K] [CharZero K] {T : ℕ}
    (edge : Fin T → N.E) (fwd : Fin T → Bool) (Y X : Matrix (Fin T) J K)
    (h : IsCirculation N.augmentedEnds (N.flowFamily owner edge (orientationSign K fwd) Y X)) :
    ∃ Y' X' : Matrix (Fin T) J ℂ,
      IsCirculation N.augmentedEnds (N.flowFamily owner edge (orientationSign ℂ fwd) Y' X') := by
  let s : Set K := Set.range (fun p : Fin T × J => Y p.1 p.2) ∪
    Set.range (fun p : Fin T × J => X p.1 p.2)
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨φ⟩ := nonempty_adjoin_ringHom_complex s hs
  let B := Algebra.adjoin ℚ s
  let YB : Matrix (Fin T) J B := fun i j =>
    ⟨Y i j, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)⟩
  let XB : Matrix (Fin T) J B := fun i j =>
    ⟨X i j, Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)⟩
  let ι : B →+* K := B.val.toRingHom
  have hYB : YB.map ι = Y := rfl
  have hXB : XB.map ι = X := rfl
  have hB : IsCirculation N.augmentedEnds
      (N.flowFamily owner edge (orientationSign B fwd) YB XB) := by
    refine IsCirculation.of_map (ι.mapMatrix : Matrix J J B →+* Matrix J J K).toAddMonoidHom
      ?_ ?_
    · intro M M' hMM
      ext i j
      exact congrFun (congrFun hMM i) j
    · convert h using 2 with a
      exact (N.flowFamily_map owner ι edge fwd YB XB a).trans (by rw [hYB, hXB])
  refine ⟨YB.map φ, XB.map φ, ?_⟩
  have := hB.map (φ.mapMatrix : Matrix J J B →+* Matrix J J ℂ).toAddMonoidHom
  convert this using 2 with a
  exact (N.flowFamily_map owner φ edge fwd YB XB a).symm

end Network

end B0073
