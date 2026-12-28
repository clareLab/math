module

public import B0176.Series.DegreewiseDomain
public import B0176.Series.DiagonalBlocks
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {X : Type w}
  {a b d r : ℕ}

def regularRepresentation (e : Module.Basis (Fin d) k K) (f : Series K X) :
    Mat (Series k X) d d :=
  Matrix.of fun i j => ⟨fun w => Algebra.leftMulMatrix e (f.coeff w) i j⟩

theorem regularRepresentation_mul (e : Module.Basis (Fin d) k K)
    (P : Mat (Series K X) a r) (Q : Mat (Series K X) r b)
    (s : Fin a) (t : Fin b) (i j : Fin d) :
    regularRepresentation e ((P * Q) s t) i j =
      ∑ p : Fin r × Fin d, regularRepresentation e (P s p.1) i p.2 *
        regularRepresentation e (Q p.1 t) p.2 j := by
  ext w
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [regularRepresentation, Matrix.of_apply, coeff_sum, coeff_mul, map_sum,
    Matrix.sum_apply, map_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem regularRepresentation_map (e : Module.Basis (Fin d) k K)
    (f : Series k X) (i j : Fin d) :
    regularRepresentation e (map (algebraMap k K) f) i j = if i = j then f else 0 := by
  ext w
  simp only [regularRepresentation, Matrix.of_apply, coeff_map, AlgHom.commutes,
    Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_def,
    Algebra.algebraMap_self_apply]
  split_ifs <;> rfl

theorem innerRank_le_of_basis (e : Module.Basis (Fin d) k K) (hd : 0 < d)
    (A : Mat (Series k X) a b) (P : Mat (Series K X) a r) (Q : Mat (Series K X) r b)
    (h : A.map (map (algebraMap k K)) = P * Q) :
    innerRank A ≤ r := by
  let E : Fin r × Fin d ≃ Fin (r * d) := finProdFinEquiv
  let U : Fin d → Mat (Series k X) a (r * d) := fun i =>
    Matrix.of fun s p => regularRepresentation e (P s (E.symm p).1) i (E.symm p).2
  let V : Fin d → Mat (Series k X) (r * d) b := fun j =>
    Matrix.of fun p t => regularRepresentation e (Q (E.symm p).1 t) (E.symm p).2 j
  have huv : ∀ i j s t, (U i * V j) s t = if i = j then A s t else 0 := by
    intro i j s t
    rw [Matrix.mul_apply, ← E.sum_comp, ← regularRepresentation_map e]
    have he : map (algebraMap k K) (A s t) = (P * Q) s t := congrFun (congrFun h s) t
    rw [he, regularRepresentation_mul]
    simp only [U, V, Matrix.of_apply, Equiv.symm_apply_apply]
  have hl := diagonal_blocks_le_width A d U V
    (fun i => Matrix.ext fun s t => by rw [huv, ite_eq_left rfl])
    (fun i j hij => Matrix.ext fun s t => by rw [huv, ite_eq_right hij]; rfl)
  rw [Nat.mul_comm r] at hl
  exact Nat.le_of_mul_le_mul_left hl hd

theorem innerRank_finite_extension [FiniteDimensional k K] (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map (algebraMap k K))) := by
  refine le_antisymm ?_ (innerRank_map_le (mapRingHom (algebraMap k K)) A)
  obtain ⟨P, Q, hPQ, -⟩ := exists_eq_mul_injective (A.map (map (algebraMap k K)))
  exact innerRank_le_of_basis (Module.finBasis k K) Module.finrank_pos A P Q hPQ

theorem innerRank_degreewise_finite_extension [FiniteDimensional k K]
    (A : Mat (degreewiseFinite k X) a b) :
    innerRank A = innerRank (A.map (mapDegreewiseFinite (algebraMap k K))) := by
  rw [← innerRank_includeMatrix A, ← innerRank_includeMatrix (A.map _)]
  exact innerRank_finite_extension (K := K) (includeMatrix A)

end B0176.Series
