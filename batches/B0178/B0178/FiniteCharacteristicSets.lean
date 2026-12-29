module

public import B0178.Configuration.Empty
public import B0178.Configuration.PrimeDivisors
public import B0178.NecessaryConditions
public import B0178.Representation.PrismMatroid
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

namespace B0178

open Polynomial

theorem mem_linearCharacteristicSet_prismMatroid {p N l : ℕ} (hp : p.Prime)
    (hd : p ∣ N) (hl : l.Prime) (hne : p ≠ l)
    (hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1) :
    p ∈ linearCharacteristicSet (prismMatroid N l) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : NeZero (l : K) := ⟨fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hl).mp
    ((CharP.cast_eq_zero_iff K p _).mp h))⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic l K) (degree_cyclotomic_pos l K hl.pos).ne'
  obtain ⟨t, ht⟩ := exists_isPrismAssignment hl (isRoot_cyclotomic_iff.mp hζ)
    (by rwa [ringChar.eq K p] : ringChar K ∣ N) hs
  rw [← ringChar.eq K p]
  exact ht.ringChar_mem_linearCharacteristicSet

theorem exists_linearCharacteristicSet_prismMatroid (N : ℕ) (hN : N ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ N < l ∧
      linearCharacteristicSet (prismMatroid N l) = {p : ℕ | p.Prime ∧ p ∣ N} := by
  obtain ⟨l, hl, hlt, hs⟩ := exists_prime_prismPoint_bound N N
  refine ⟨l, hl, hlt, subset_antisymm (linearCharacteristicSet_prismMatroid_subset hN) ?_⟩
  rintro p ⟨hp, hd⟩
  have hpN := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd
  exact mem_linearCharacteristicSet_prismMatroid hp hd hl (hpN.trans_lt hlt).ne hs

theorem exists_finite_joint_characteristic_sets {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) :
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c := by
  obtain ⟨N, hN, rfl⟩ := exists_prime_divisors hc hp
  obtain ⟨l, hl, -, he⟩ := exists_linearCharacteristicSet_prismMatroid N hN
  exact exists_joint_of_prism_linear hN hl.two_le he.ge

theorem finiteJointCharacteristicSets : Statements.FiniteJointCharacteristicSets := by
  refine ⟨fun c n M hE h => finite_subset_primes_of_hasCharacteristicSets hE h, ?_⟩
  intro c hc hp
  by_cases h : c = ∅
  · subst h
    obtain ⟨M, hE, hM, hs, hν⟩ := emptyInitialCharacteristicSet
    refine ⟨102, M, fun _ => rfl, hE, hM, hs, fun R _ _ _ ν hv => ?_⟩
    obtain ⟨a, ha⟩ := hν R ν hv
    exact ⟨a, ha.subset⟩
  · obtain ⟨n, M, hE, hM, hs, hν⟩ := exists_finite_joint_characteristic_sets hc hp
    exact ⟨n, M, fun h' => absurd h' h, hE, hM, hs, hν⟩

end B0178
