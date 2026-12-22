module

public import B0006.Extraction

@[expose] public section

namespace B0006
open Finset Statements

variable {g : Graph} {k r s d l : Nat} {B : Blocks} {Q : BlockCNF} {read : BlockFunction}

theorem pebbling_of_refutes (hk : 0 < k) (pos : 0 < r)
    (disj : (blocks (formula g) : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card ≤ r)
    (free : NonAuthoritarian k (blocks (formula g)) B read)
    (origin : Origin (formula g) Q read) (h : Refutes Q k s Semantic d l) :
    ∃ t, Complete g (2 * supportBound k r s + 1) t ∧ t+1 ≤ 4*d ∧ t+1 ≤ 4*l := by
  obtain ⟨u, v, target, le⟩ := space_and_downloads hk pos disj size free origin h
  obtain ⟨t, run, hlen⟩ := extract_pebbling target
  have h₁ := hlen.trans (Nat.mul_le_mul_left 4 le)
  exact ⟨t, run, h₁, h₁.trans (Nat.mul_le_mul_left 4 (downloads_le_length h))⟩

theorem pebbling_transfer : PebblingTransfer := by
  intro k s d l g B hk disj size h
  have free := xor_free (k := k) (J := blocks (formula g)) (B := B)
    (fun i hi => by rw [size _ hi]; omega)
  exact pebbling_of_refutes hk (Nat.succ_pos k) disj (fun i hi => (size i hi).le)
    free (expansion_spec free).origin h

end B0006
