module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace B0007.Universal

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

def testValue (φ : F → ZMod 2) (params : F × F) (i : ℕ) : ZMod 2 :=
  φ (params.2 * params.1 ^ i)

section Scaled

variable [Fintype F] [Algebra (ZMod 2) F]

theorem scaled_surjective (φ : F →ₗ[ZMod 2] ZMod 2) (nz : φ ≠ 0) :
    Function.Surjective (fun b : F => φ.comp (LinearMap.mulLeft (ZMod 2) b)) := by
  let scale (b : F) := φ.comp (LinearMap.mulLeft (ZMod 2) b)
  have inj : Function.Injective scale := by
    intro b c eq
    by_contra ne
    apply nz
    ext x
    have same := LinearMap.congr_fun eq ((b - c)⁻¹ * x)
    simp only [scale, LinearMap.comp_apply, LinearMap.mulLeft_apply] at same
    have zero : φ ((b - c) * ((b - c)⁻¹ * x)) = 0 := by
      rw [sub_mul, map_sub, same, sub_self]
    rwa [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ne), one_mul] at zero
  let B := Module.Basis.ofVectorSpace (ZMod 2) F
  let e : (F →ₗ[ZMod 2] ZMod 2) ≃ F := (B.equivFun.trans (B.constr (ZMod 2))).toEquiv.symm
  have onto := Finite.surjective_of_injective (e.injective.comp inj)
  intro read
  obtain ⟨b, hb⟩ := onto (e read)
  exact ⟨b, e.injective hb⟩

end Scaled

variable [Fintype F]

def testVectors (φ : F → ZMod 2) (N : ℕ) : Finset (Fin N → ZMod 2) :=
  Finset.univ.image fun params : F × F => fun i : Fin N => testValue φ params i

theorem exists_universal_vectors [CharP F 2] (large : 2 ^ R * N < Fintype.card F) :
    ∃ φ : F → ZMod 2, (testVectors φ N).card ≤ Fintype.card F ^ 2 ∧
      ∀ (I : Finset ℕ) (bound : ∀ i ∈ I, i < N), I.card ≤ R →
        ∀ bits : I → ZMod 2, ∃ w ∈ testVectors φ N,
          ∀ i : I, w ⟨i, bound i i.property⟩ = bits i := by
  let := ZMod.algebra F 2
  obtain ⟨φ, test, _⟩ := Submodule.exists_le_ker_of_notMem
    (show (1 : F) ∉ (⊥ : Submodule (ZMod 2) F) by simp)
  have nz : φ ≠ 0 := fun h => test (by rw [h]; rfl)
  refine ⟨φ, Finset.card_image_le.trans (by simp [Fintype.card_prod, pow_two]),
    fun I bound small bits => ?_⟩
  obtain ⟨a, good⟩ := exists_good I bound small large
  obtain ⟨read, ok⟩ := interpolate (independent_of_good good) bits
  obtain ⟨b, rfl⟩ := scaled_surjective φ nz read
  exact ⟨_, Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, ok⟩

end B0007.Universal
