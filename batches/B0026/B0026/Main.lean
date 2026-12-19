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
  have C := (Cover.ofPartition (full := SetFull)
    (fun S T hS hST i => (hS i).imp fun _ hx => hST hx) h).toFam
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using upper C

theorem lower_bound {n b d : ℕ} (hn : 0 < n) (h : 2 * d ≤ b * (n + 1)) :
    ∃ P, Partitions (b := b) (n := n) d P := by
  obtain ⟨C⟩ := blockCover hn b
  have hd : d ≤ b * (n + 1) / 2 := by
    generalize b * (n + 1) = k at h ⊢
    omega
  exact (C.mono hd).toSets.isPartition

theorem interval_depth : IntervalDepth :=
  fun _ _ _ hn => ⟨fun ⟨_, h⟩ => upper_bound hn h, lower_bound hn⟩

theorem one_block {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (∃ P, Partitions (b := 1) (n := n) d P) ↔ d ≤ (n + 1) / 2 := by
  rw [interval_depth n 1 d hn]
  omega

theorem one_block_attained {n : ℕ} (hn : 0 < n) :
    ∃ P, Partitions (b := 1) (n := n) ((n + 1) / 2) P :=
  (one_block hn _).2 le_rfl

theorem two_blocks {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (∃ P, Partitions (b := 2) (n := n) d P) ↔ d ≤ n + 1 := by
  rw [interval_depth n 2 d hn]
  omega

theorem two_blocks_attained {n : ℕ} (hn : 0 < n) :
    ∃ P, Partitions (b := 2) (n := n) (n + 1) P :=
  (two_blocks hn _).2 le_rfl

end B0026
