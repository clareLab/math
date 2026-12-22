module

public import B0026.Statements.Main
public import B0026.Partition
public import B0026.UpperBound
public import B0026.Construction

@[expose] public section

namespace B0026
open Statements

theorem upper_bound {n b d : ℕ} (hn : 0 < n)
    {P : Finset (Finset (Fin b × Fin n) × Finset (Fin b × Fin n))} (h : Partitions d P) :
    2 * d ≤ b * (n + 1) := by
  have C := (IntervalPartition.ofPartition (full := MeetsAllBlocks)
    (fun S T hS hST i => (hS i).imp fun _ hx => hST hx) h).toFam
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using upper C

theorem lower_bound {n b d : ℕ} (hn : 0 < n) (h : 2 * d ≤ b * (n + 1)) :
    ∃ P, Partitions (b := b) (n := n) d P := by
  obtain ⟨C⟩ := blockPartition hn b
  have hd : d ≤ b * (n + 1) / 2 := by
    generalize b * (n + 1) = k at h ⊢
    omega
  exact (C.mono hd).toSets.isPartition

theorem interval_depth : IntervalDepth :=
  fun _ _ _ hn => ⟨fun ⟨_, h⟩ => upper_bound hn h, lower_bound hn⟩

end B0026
