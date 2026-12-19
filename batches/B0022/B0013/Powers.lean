module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace B0013.Powers

open Polynomial

variable {F : Type*} [Field F] {N R : ℕ}

private theorem nonzero {S : Finset ℕ} (nonempty : S.Nonempty) :
    (∑ i ∈ S, (X : F[X]) ^ i) ≠ 0 := by
  obtain ⟨j, hj⟩ := nonempty
  intro eq
  have h := congrArg (fun p : F[X] => p.coeff j) eq
  simp [coeff_X_pow, hj] at h

theorem exists_good [Fintype F] (I : Finset ℕ) (bound : ∀ i ∈ I, i < N)
    (small : I.card ≤ R) (large : 2 ^ R * N < Fintype.card F) :
    ∃ a : F, ∀ S ⊆ I, S.Nonempty → (∑ i ∈ S, a ^ i) ≠ 0 := by
  classical
  let p (S : Finset ℕ) := ∑ i ∈ S, (X : F[X]) ^ i
  let bad (S : Finset ℕ) := (p S).roots.toFinset
  have cap (S : Finset ℕ) (sub : S ∈ I.powerset) : (bad S).card ≤ N := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' (p S)).trans ?_)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact (bound i (Finset.mem_powerset.mp sub hi)).le
  have size : (I.powerset.biUnion bad).card < (Finset.univ : Finset F).card := by
    refine (Finset.card_biUnion_le_card_mul _ bad N cap).trans_lt ?_
    rw [Finset.card_powerset, Finset.card_univ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) small)).trans_lt large
  obtain ⟨a, _, good⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  refine ⟨a, fun S sub ne zero =>
    good (Finset.mem_biUnion.mpr ⟨S, Finset.mem_powerset.mpr sub, ?_⟩)⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (nonzero ne)).mpr
  simpa only [IsRoot, eval_finsetSum, eval_pow, eval_X] using zero

section Binary

variable [Module (ZMod 2) F]

theorem independent_of_good {a : F} {I : Finset ℕ}
    (good : ∀ S ⊆ I, S.Nonempty → (∑ i ∈ S, a ^ i) ≠ 0) :
    LinearIndependent (ZMod 2) (fun i : I => a ^ (i : ℕ)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g relation i
  by_contra hi
  let support := Finset.univ.filter (fun j : I => g j ≠ 0)
  have sub : support.image Subtype.val ⊆ I := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact j.property
  have ne : support.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  apply good _ sub (ne.image _)
  rw [Finset.sum_image Subtype.val_injective.injOn]
  unfold support
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) relation
  intro j _
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases binary (g j) with z | z <;> simp [z]

theorem exists_independent [Fintype F] (I : Finset ℕ) (bound : ∀ i ∈ I, i < N)
    (small : I.card ≤ R) (large : 2 ^ R * N < Fintype.card F) :
    ∃ a : F, LinearIndependent (ZMod 2) (fun i : I => a ^ (i : ℕ)) := by
  obtain ⟨a, good⟩ := exists_good I bound small large
  exact ⟨a, independent_of_good good⟩

theorem interpolate {ι : Type*} {v : ι → F} (ind : LinearIndependent (ZMod 2) v)
    (bits : ι → ZMod 2) : ∃ read : F →ₗ[ZMod 2] ZMod 2, ∀ i, read (v i) = bits i := by
  obtain ⟨inv, left⟩ :=
    LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp ind)
  refine ⟨(Finsupp.linearCombination (ZMod 2) bits).comp inv, fun i => ?_⟩
  have hi := LinearMap.congr_fun left (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at hi
  rw [LinearMap.comp_apply, hi, Finsupp.linearCombination_single, one_smul]

end Binary

end B0013.Powers
