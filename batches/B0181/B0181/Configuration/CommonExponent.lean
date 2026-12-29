module

public import B0181.Skew.PowerRelations
public import B0181.Primes.Multipliers

@[expose] public section

open B0178

namespace B0181

variable {ι Λ A M R : Type} [Finite ι] [Finite Λ] {S : GateSystem Λ A M}

theorem exists_power_eq_one_algebraicClosure {p : ℕ} [Fact p.Prime]
    (x : ι → AlgebraicClosure (ZMod p)) (hx : ∀ i, x i ≠ 0) :
    ∃ h : ℕ, 0 < h ∧ ∀ i, x i ^ h = 1 := by
  let L := IntermediateField.adjoin (ZMod p) (Set.range x)
  have : Finite L := Module.finite_of_finite (ZMod p)
  let y : ι → L := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hn (i : ι) : y i ≠ 0 := fun h => hx i (congrArg L.val h)
  refine ⟨Nat.card Lˣ, Nat.card_pos, fun i => ?_⟩
  have H : Units.mk0 (y i) (hn i) ^ Nat.card Lˣ = 1 := pow_card_eq_one'
  have he : y i ^ Nat.card Lˣ = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0] using
      congrArg (fun z : Lˣ => (z : L)) H
  simpa [y] using congrArg L.val he

namespace GateSystem

def linearPrimes (S : GateSystem Λ A M) : Set ℕ :=
  {p | ∃ _ : Fact p.Prime, ∃ v : Λ → AlgebraicClosure (ZMod p), IsGateValuation S v}

def monomialPrimes (S : GateSystem Λ A M) (r : R → Λ) : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
    (n : Λ → ℕ) (c : Λ → L), S.IsMonomialSolution p n c ∧ ∀ s, n (r s) = 0}

theorem exists_common_exponent {l : Set ℕ} (hl : l.Finite) (hS : l ⊆ S.linearPrimes) :
    ∃ h : ℕ, 0 < h ∧ ∀ p ∈ l, ∃ (L : Type) (_ : Field L) (_ : Infinite L)
      (v : Λ → L), ringChar L = p ∧ IsGateValuation S v ∧ ∀ i, v i ^ h = 1 := by
  classical
  have H (p : l) : ∃ h : ℕ, 0 < h ∧ ∃ (L : Type) (_ : Field L) (_ : Infinite L)
      (v : Λ → L), ringChar L = p.val ∧ IsGateValuation S v ∧ ∀ i, v i ^ h = 1 := by
    obtain ⟨hp, v, hv⟩ := hS p.property
    obtain ⟨h, hh, he⟩ := exists_power_eq_one_algebraicClosure v hv.ne_zero
    let L := AlgebraicClosure (ZMod p.val)
    have : CharP L p.val := charP_of_injective_algebraMap (algebraMap (ZMod p.val) L).injective _
    exact ⟨h, hh, L, inferInstance, inferInstance, v, ringChar.eq L _, hv, he⟩
  choose h hh he using H
  let : Fintype l := hl.fintype
  refine ⟨∏ p, h p, Finset.prod_pos fun i _ => hh i, fun p hp => ?_⟩
  obtain ⟨L, _, _, v, hL, hv, hu⟩ := he ⟨p, hp⟩
  refine ⟨L, inferInstance, inferInstance, v, hL, hv, fun i => ?_⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem h (Finset.mem_univ (⟨p, hp⟩ : l))
  rw [hd, pow_mul, hu, one_pow]

end GateSystem

end B0181
