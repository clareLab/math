module

public import B0009.SemanticBatch

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling
open Finset Resolution

namespace Replay

abbrev bits := Limits.bits

def lineWidth (k : Nat) := 3*(k+1)

def axiomCost (k : Nat) := 2^(3*(k+1))

noncomputable def bundle (k : Nat) (A : Clause) : Family :=
  (expansion (bits k) (xorRead (bits k)) A).image asDNF

noncomputable def problem (g : Graph) (k : Nat) := xorSubstitute (formula g) (bits k)

variable {k n : Nat} {A : Clause}

theorem correct (k : Nat) (F : BlockCNF) :
    Substitution F (xorRead (bits k)) (expansion (bits k) (xorRead (bits k))) := by
  apply expansion_spec (k := k)
  exact xor_free (fun _ _ => by simp [bits, Limits.bits, Limits.row_card])

theorem count (k : Nat) (h : A.card ≤ n) : (bundle k A).card ≤ 2^(n*(k+1)) :=
  card_image_le.trans (expansion_size h (fun _ _ => (Limits.row_card ..).le)).1

theorem bundle_models (k : Nat) (A : Clause) (a : Assignment) :
    Models (bundle k A) a ↔ Hit (xorRead (bits k)) a A := by
  rw [(correct k {A}) A (mem_singleton_self _) a]
  simp only [Models, bundle, forall_mem_image, clause_iff]

end Replay
end B0009.Pebbling
