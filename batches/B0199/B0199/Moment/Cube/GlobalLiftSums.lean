module

public import B0199.Moment.Cube.CubePlaces
public import B0199.Moment.Algebra.Subsets

public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField B0199.Moment
open Finset
open B0199.Moment.Algebra (mobius cornerSet)

theorem mobius_sum_powerset {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M]
    (Y : Finset S → M) (J : Finset S) :
    mobius (fun ε => ∑ K ∈ (cornerSet ε).powerset, Y K) J = Y J := by
  rw [Algebra.mobius_eq]
  simp_rw [Algebra.cornerSet_symm]
  rw [sum_congr rfl fun U hU => by
    rw [Algebra.sum_powerset_ite (mem_powerset.mp hU) Y, smul_sum], sum_comm]
  have e : ∀ K ∈ J.powerset, (∑ U ∈ J.powerset,
      ((-1 : ℤ) ^ (J \ U).card) • if K ⊆ U then Y K else 0) =
      (if K = J then (1 : ℤ) else 0) • Y K := by
    intro K hK
    simp_rw [smul_ite, smul_zero]
    rw [← sum_filter, ← sum_smul, Algebra.sum_superset_neg_one (mem_powerset.mp hK)]
  rw [sum_congr rfl e]
  simp_rw [ite_smul, one_smul, zero_smul]
  simp only [sum_ite_eq', mem_powerset_self, ↓reduceIte]

variable {D : Datum} {T : Set (SpaceP D.p D.n)} {m : ℕ}

theorem normalised_of_coefficients (Y : Finset (Position m) → SpaceP D.p D.n)
    (hY : ∀ K, Y K ∈ Algebra.lamPowSet D.Z (latSub D T) K.card) :
    Algebra.NormalisedB D.Z (latSub D T)
      (fun ε : Algebra.Cube (Position m) => ∑ K ∈ (cornerSet ε).powerset, Y K) := by
  intro J
  rw [mobius_sum_powerset]
  exact hY J

theorem boolResidue_of_coefficients (Y : Finset (Position m) → SpaceP D.p D.n)
    (J : Finset (Position m)) :
    boolResidue D T (fun ε : Algebra.Cube (Position m) => ∑ K ∈ (cornerSet ε).powerset, Y K) J =
      toResidue D T 1 ((Ring.inverse (lam D) ^ J.card) (Y J)) := by
  unfold boolResidue
  rw [mobius_sum_powerset]

end B0199.Moment.Cube
