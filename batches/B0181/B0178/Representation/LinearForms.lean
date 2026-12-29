module

public import B0178.Statements.Main
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section

namespace B0178

open MvPolynomial

variable {K : Type} [Field K] {m : ℕ}

theorem algebraicIndependent_linearForms_iff {ι : Type} (v : ι → Fin m → K) :
    AlgebraicIndependent K
        (fun i => Fintype.linearCombination K (X : Fin m → MvPolynomial (Fin m) K) (v i)) ↔
      LinearIndependent K v := by
  set L := Fintype.linearCombination K (X : Fin m → MvPolynomial (Fin m) K)
  constructor
  · intro h
    exact LinearIndependent.of_comp L h.linearIndependent
  · intro hv
    set f := Finsupp.linearCombination K v
    have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hv
    obtain ⟨φ, hφ⟩ := f.exists_leftInverse_of_injective hker
    set T := Finsupp.linearCombination K (X : ι → MvPolynomial ι K)
    let Ψ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial ι K :=
      aeval fun j => T (φ (Pi.single j 1))
    have hΨL : Ψ.toLinearMap ∘ₗ L = T ∘ₗ φ := by
      apply (Pi.basisFun K (Fin m)).ext
      intro j
      simp [L, Ψ, Fintype.linearCombination_apply, Pi.single_apply]
    have hleft : Ψ.comp (aeval fun i => L (v i)) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i
      have h1 : Ψ (L (v i)) = T (φ (v i)) := LinearMap.congr_fun hΨL (v i)
      have h2 : φ (v i) = Finsupp.single i 1 := by
        have : f (Finsupp.single i 1) = v i := by simp [f]
        rw [← this]
        exact LinearMap.congr_fun hφ _
      simp [h1, h2, T]
    refine algebraicIndependent_iff_injective_aeval.2 fun p q hpq => ?_
    have hp := AlgHom.congr_fun hleft p
    have hq := AlgHom.congr_fun hleft q
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hp hq
    rw [← hp, ← hq, hpq]

variable {α : Type}

theorem ringChar_mem_insert_zero_primes (K : Type) [Field K] : ringChar K ∈ insert 0 primes := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem linearCharacteristicSet_subset (M : Matroid α) :
    linearCharacteristicSet M ⊆ insert 0 primes := by
  rintro c ⟨K, _, m, v, rfl, -⟩
  exact ringChar_mem_insert_zero_primes K

theorem algebraicCharacteristicSet_subset (M : Matroid α) :
    algebraicCharacteristicSet M ⊆ insert 0 primes := by
  rintro c ⟨K, _, rfl, -⟩
  exact ringChar_mem_insert_zero_primes K

theorem flockCharacteristicSet_subset [Fintype α] [DecidableEq α] (M : Matroid α) :
    flockCharacteristicSet M ⊆ primes :=
  fun _ h => h.1

theorem isAlgebraicOver_of_linear (M : Matroid α) (v : α → Fin m → K)
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i)) :
    IsAlgebraicOver M K := by
  set L := Fintype.linearCombination K (X : Fin m → MvPolynomial (Fin m) K)
  set ι := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K)
    (FractionRing (MvPolynomial (Fin m) K))
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  refine ⟨FractionRing (MvPolynomial (Fin m) K), inferInstance, inferInstance,
    fun i => ι (L (v i)), fun I => ?_⟩
  rw [hv I]
  constructor
  · intro h
    exact ((algebraicIndependent_linearForms_iff fun i : I => v i).2 h).map' hinj
  · intro h
    exact (algebraicIndependent_linearForms_iff fun i : I => v i).1 (h.of_comp ι)

theorem linearCharacteristicSet_subset_algebraicCharacteristicSet (M : Matroid α) :
    linearCharacteristicSet M ⊆ algebraicCharacteristicSet M := by
  rintro c ⟨K, _, m, v, rfl, hv⟩
  exact ⟨K, inferInstance, rfl, isAlgebraicOver_of_linear M v hv⟩

end B0178
