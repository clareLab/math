module

public import B0181.Skew.Involution
public import B0178.Flock.CharacteristicSet
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

open B0178

namespace B0181

variable (k : Type) [Field k]

theorem infinite_fractionRing_mvPolynomial : Infinite (FractionRing (MvPolynomial ℕ k)) :=
  Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial ℕ k)
    (FractionRing (MvPolynomial ℕ k)))

theorem charP_fractionRing_mvPolynomial (p : ℕ) [CharP k p] :
    CharP (FractionRing (MvPolynomial ℕ k)) p :=
  charP_of_injective_algebraMap (algebraMap k (FractionRing (MvPolynomial ℕ k))).injective p

theorem exists_algebraicIndependent_fractionRing_mvPolynomial (m : ℕ) :
    ∃ t : Fin m → FractionRing (MvPolynomial ℕ k), AlgebraicIndependent k t := by
  have h1 : AlgebraicIndependent k (fun i : Fin m => (MvPolynomial.X (i : ℕ) : MvPolynomial ℕ k)) :=
    (MvPolynomial.algebraicIndependent_X ℕ k).comp _ Fin.val_injective
  exact ⟨_, h1.map' (f := IsScalarTower.toAlgHom k (MvPolynomial ℕ k)
    (FractionRing (MvPolynomial ℕ k))) (IsFractionRing.injective _ _)⟩

variable {k}

theorem mem_characteristicSets_of_linearIndependent {α : Type} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ) {p : ℕ} [Fact p.Prime] [CharP k p] {Ω : Type}
    [Field Ω] [Algebra k Ω] [CharP Ω p] [Infinite Ω] {d : ℕ}
    (v : α → Fin d → additivePolynomialFractionRing k p Ω)
    (hv : ∀ I : Set α, M.Indep I ↔
      LinearIndependent (additivePolynomialFractionRing k p Ω) (fun i : I => v i))
    (ht : ∀ m : ℕ, ∃ t : Fin m → Ω, AlgebraicIndependent k t) :
    p ∈ algebraicCharacteristicSet M ∧ p ∈ algebraicCharacteristicSet M✶ ∧
      p ∈ flockCharacteristicSet M := by
  obtain ⟨h1, h2⟩ := isAlgebraicOver_and_dual_of_linearIndependent M hE v hv ht
  have hA : p ∈ algebraicCharacteristicSet M := ⟨k, inferInstance, ringChar.eq k p, h1⟩
  exact ⟨hA, ⟨k, inferInstance, ringChar.eq k p, h2⟩,
    mem_flockCharacteristicSet_of_mem_algebraicCharacteristicSet Fact.out hA⟩

end B0181
