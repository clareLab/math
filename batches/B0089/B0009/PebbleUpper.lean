module

public import B0009.SemanticBatch

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling
open Finset Resolution

namespace XorPebbling

abbrev bits := XorBlocks.bits

def lineWidth (k : Nat) := 3*(k+1)

def expansionSize (k : Nat) := 2^(3*(k+1))

noncomputable def bundle (k : Nat) (A : Clause) : Family :=
  (expansion (bits k) (xorSubst (bits k)) A).image asDNF

noncomputable def problem (g : Graph) (k : Nat) := xorSubstitute (formula g) (bits k)

variable {k n : Nat} {A : Clause}

theorem correct (k : Nat) (F : BlockCNF) :
    Substitution F (xorSubst (bits k)) (expansion (bits k) (xorSubst (bits k))) := by
  apply expansion_spec (k := k)
  exact xor_free (fun _ _ => by simp [bits, XorBlocks.bits, XorBlocks.row_card])

theorem count (k : Nat) (h : A.card ≤ n) : (bundle k A).card ≤ 2^(n*(k+1)) :=
  card_image_le.trans (expansion_size h (fun _ _ => (XorBlocks.row_card ..).le)).1

theorem bundle_models (k : Nat) (A : Clause) (a : Assignment) :
    Models (bundle k A) a ↔ Sat (xorSubst (bits k)) a A := by
  rw [(correct k {A}) A (mem_singleton_self _) a]
  simp only [Models, bundle, forall_mem_image, clause_iff]

end XorPebbling
end B0009.Pebbling
