module

public import B0009.RepeatedUpper
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution Replay

variable {k s : Nat}

theorem Shape.variables (p : Shape) (hk : 0 < k) :
    p.vertices.card ≤ (blocks (problem p.graph k)).card := by
  let f (i : Nat) := Nat.pair i 0
  have inj : Function.Injective f := fun _ _ he => (Nat.pair_eq_pair.mp he).1
  rw [← card_image_of_injective p.vertices inj]
  apply card_le_card
  intro b hb
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
  let A := axiomAt p.graph v
  have ha : A ∈ formula p.graph := mem_insert_of_mem (mem_image_of_mem _ hv)
  have clean : ProperClause A := by
    refine (proper_iff A).mpr ⟨fun i => decide (i ≠ v), ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | pre
    · simp
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp pre
      have ne : u ≠ v := fun e => p.graph.loopless v hv (e ▸ hu)
      simp [ne]
  have free := xor_free (k := k) (B := bits k) (J := blocks (formula p.graph))
    (fun _ _ => by simp [bits, Limits.bits, Limits.row_card])
  obtain ⟨a, no⟩ := (proper_iff_falsifiable hk (Nat.succ_pos k) (Limits.apart k _)
    (fun _ _ => (Limits.row_card ..).le) free (fun _ hl => mem_blocks ha hl)).mp clean
  have fail := mt ((correct k (formula p.graph)) A ha a).mpr no
  push Not at fail
  obtain ⟨C, hC, _⟩ := fail
  have mem : C ∈ problem p.graph k := mem_biUnion.mpr ⟨A, ha, hC⟩
  obtain ⟨T, _, rfl⟩ := mem_image.mp hC
  have used : f v ∈ bitSet (bits k) A :=
    mem_biUnion.mpr ⟨(v, true), mem_insert_self .., mem_image_of_mem _
      (mem_range.mpr (Nat.succ_pos k))⟩
  exact mem_blocks mem (mem_image_of_mem _ used)

def budget (k s : Nat) := 2 * supportBound k (k+1) s + 1

end B0009.Pebbling.Repeated
