module

public import B0009.PebbleExtraction

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling
open Finset Resolution

variable {g : Graph} {k r s d l : Nat} {B : Blocks} {Q : BlockCNF} {read : SubstFn}

theorem strategy (hk : 0 < k) (pos : 0 < r)
    (disj : (blocks (formula g) : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card ≤ r)
    (free : NonAuthoritarian k (blocks (formula g)) B read)
    (origin : Origin (formula g) Q read) (h : Refutes Q k s Semantic d l) :
    ∃ t, Complete g (2 * supportBound k r s + 1) t ∧ t+1 ≤ 4*d ∧ t+1 ≤ 4*l := by
  obtain ⟨u, v, target, le⟩ := space_and_downloads hk pos disj size free origin h
  obtain ⟨t, run, hcount⟩ := extract target
  have h₁ := hcount.trans (Nat.mul_le_mul_left 4 le)
  exact ⟨t, run, h₁, h₁.trans (Nat.mul_le_mul_left 4 (source_downloads h))⟩

theorem xor_strategy (hk : 0 < k)
    (disj : (blocks (formula g) : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card = k+1)
    (h : Refutes (xorSubstitute (formula g) B) k s Semantic d l) :
    ∃ t, Complete g (2 * supportBound k (k+1) s + 1) t ∧ t+1 ≤ 4*d ∧ t+1 ≤ 4*l := by
  have free := xor_free (k := k) (J := blocks (formula g)) (B := B)
    (fun i hi => by rw [size _ hi]; omega)
  exact strategy hk (Nat.succ_pos k) disj (fun i hi => (size i hi).le)
    free (expansion_spec free).origin h

end B0009.Pebbling
