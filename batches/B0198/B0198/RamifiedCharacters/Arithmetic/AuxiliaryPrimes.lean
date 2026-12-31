module

public import B0198.RamifiedCharacters.Arithmetic.IdealPairCharacter
import Mathlib.NumberTheory.NumberField.ClassNumber

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem auxiliary_primes : Statements.AuxiliaryPrimes := by
  classical
  intro K L _ _ _ _ _ _ _ B f
  let A := {p : PrimeIdeal K // (2 : 𝓞 K) ∉ p.asIdeal}
  let C := ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range
  let v : A → C := fun p => idealClassModSquares (primeIntegralIdeal p.val)
  let R := Set.range v
  have rep (c : R) : ∃ p : A, v p = c.val := c.property
  choose a ha using rep
  let : Fintype R := Fintype.ofFinite R
  let S := Finset.univ.image (fun c : R => f (a c).val)
  have bound : S.card ≤ Nat.card C := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  refine ⟨S, bound, ?_⟩
  intro q hq out
  let b : A := ⟨q, hq⟩
  let c : R := ⟨v b, b, rfl⟩
  have mem : f (a c).val ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have ne : q ≠ (a c).val := fun e => out (e.symm ▸ mem)
  obtain ⟨χ, hχ⟩ := prime_pair_character K L q (a c).val hq (a c).property ne (ha c).symm
  refine ⟨χ, ?_⟩
  intro r P hr nr prime lies
  have neq : r ≠ (a c).val := fun e => nr (e.symm ▸ mem)
  rw [hχ r P hr prime lies, or_iff_left neq]

end B0198.RamifiedCharacters
