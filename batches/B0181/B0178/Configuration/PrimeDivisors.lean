module

public import B0178.Representation.PrismCoordinates
public import B0178.Valuation.Relabel
public import B0178.Flock.InitialMatroid
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ}

theorem hasPrismBases_isBase :
    HasPrismBases {s : Finset (PrismPoint N l) | (prismMatroid N l).IsBase ↑s} := by
  have ha : OnPencil .X (A : PrismPoint N l) := ⟨trivial, by simp⟩
  have hb : OnPencil .Y (B : PrismPoint N l) := ⟨trivial, by simp⟩
  have hz : OnPencil .Z (Z0 : PrismPoint N l) := ⟨trivial, by simp⟩
  have hu : OnPencil .X (X1 : PrismPoint N l) := ⟨trivial, by simp⟩
  refine ⟨fun _ h => h, hb.isBase ha trivial trivial (by simp), ?_,
    hb.isBase hu trivial trivial (by simp), hb.isBase hz trivial trivial (by simp),
    ha.isBase hz trivial trivial (by simp), ?_, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, triple_swap₁₂]
    exact prismMatroid_isBase_of_mem .X hu.1 ha.1 (by simp) (by simp [PrismLine.Mem])
  · exact fun c i => hb.isBase (onPencil_xVertex c i) trivial trivial (by simp)
  · intro c i
    by_cases h : i.val % 2 = 0
    · exact ha.isBase (onPencil_edge_Y c i h) trivial trivial (by simp)
    · exact ha.isBase (onPencil_edge_Z c i (by omega)) trivial trivial (by simp)
  · exact fun c i h => hb.isBase (onPencil_edge_Z c i h) trivial trivial (by simp)

theorem prime_of_mem_linearCharacteristicSetOfBases {α : Type} {S : Set (Finset α)}
    {p : ℕ} (hp : p ∈ linearCharacteristicSetOfBases S) (hN : N ≠ 0) (hd : p ∣ N) :
    p.Prime := by
  obtain ⟨K, _, _, _, rfl, -⟩ := hp
  rcases ringChar_mem_insert_zero_primes K with h | h
  · change ringChar K = 0 at h
    rw [h, zero_dvd_iff] at hd
    exact (hN hd).elim
  exact h

theorem linearCharacteristicSet_prismMatroid_subset (hN : N ≠ 0) :
    linearCharacteristicSet (prismMatroid N l) ⊆ {p | p.Prime ∧ p ∣ N} := by
  rw [← linearCharacteristicSetOfBases_isBase prismMatroid_ground]
  intro p hp
  have hd := hasPrismBases_isBase.dvd_of_mem hp
  exact ⟨prime_of_mem_linearCharacteristicSetOfBases hp hN hd, hd⟩

theorem exists_initialBases_prismMatroid {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α : Type} [DecidableEq α] (e : PrismPoint N l ≃ α)
    (hN : N ≠ 0) (hl : 2 ≤ l)
    (ν : Finset α → R) (hν : IsMatroidValuation ((prismMatroid N l).mapEquiv e) ν) :
    ∃ a : α → R, linearCharacteristicSetOfBases
      (initialBases ((prismMatroid N l).mapEquiv e) ν a) ⊆ {p | p.Prime ∧ p ∣ N} := by
  obtain ⟨a, ha⟩ := exists_initialBases_dvd hl (hν.of_mapEquiv e)
  refine ⟨a ∘ e.symm, fun p hp => ?_⟩
  have hd := ha p (linearCharacteristicSetOfBases_mapEquiv_subset e a hp)
  exact ⟨prime_of_mem_linearCharacteristicSetOfBases hp hN hd, hd⟩

theorem exists_prime_divisors {c : Set ℕ} (hc : c.Finite) (hp : c ⊆ primes) :
    ∃ N : ℕ, N ≠ 0 ∧ {p : ℕ | p.Prime ∧ p ∣ N} = c := by
  refine ⟨∏ p ∈ hc.toFinset, p, Finset.prod_ne_zero_iff.mpr fun p h =>
    (show p.Prime from hp (hc.mem_toFinset.mp h)).ne_zero, ?_⟩
  ext p
  constructor
  · rintro ⟨h, hd⟩
    obtain ⟨q, hq, hq'⟩ := (Prime.dvd_finsetProd_iff h.prime id).mp hd
    have hqc := hc.mem_toFinset.mp hq
    rwa [(Nat.prime_dvd_prime_iff_eq h (hp hqc)).mp hq']
  · intro h
    exact ⟨hp h, Finset.dvd_prod_of_mem id (hc.mem_toFinset.mpr h)⟩

theorem exists_joint_of_prism_linear (hN : N ≠ 0) (hl : 2 ≤ l)
    (h : {p : ℕ | p.Prime ∧ p ∣ N} ⊆ linearCharacteristicSet (prismMatroid N l)) :
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      (let c := {p : ℕ | p.Prime ∧ p ∣ N}
       HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c) := by
  let e := Fintype.equivFin (PrismPoint N l)
  have he : ((prismMatroid N l).mapEquiv e).E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, prismMatroid_ground, Set.image_univ, e.surjective.range_eq]
  have hL := subset_antisymm (linearCharacteristicSet_prismMatroid_subset hN) h
  refine ⟨_, _, he, isSimpleRankThree_prismMatroid.mapEquiv e, ?_,
    fun _ _ _ _ => exists_initialBases_prismMatroid e hN hl⟩
  exact hasCharacteristicSets_of_initialBases he (fun _ hp => hp.1)
    ((linearCharacteristicSet_mapEquiv _ e).trans hL) (exists_initialBases_prismMatroid e hN hl)

end B0178
