module

public import B0198.RamifiedCharacters.Algebra.AffineDifferenceSpan
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Compactness.Compact

public section

namespace B0198.RamifiedCharacters

theorem compact_span : Statements.CompactSpan := by
  intro A V _ _ _ _ _ _ h s hs
  obtain ⟨L, op, fg⟩ := h
  let U := fun v : V => {x | x - v ∈ L}
  have openU (v : V) : IsOpen (U v) :=
    op.preimage (continuous_id.sub (continuous_const (y := v)))
  have cover : s ⊆ ⋃ v, U v := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, by simp [U]⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U openU cover
  have fin : (Submodule.span A (t : Set V)).FG := ⟨t, rfl⟩
  apply (fg.sup fin).of_le
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨v, h⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hv, hvx⟩ := Set.mem_iUnion.mp h
  exact Submodule.mem_sup.mpr ⟨x - v, hvx, v, Submodule.subset_span hv, sub_add_cancel x v⟩

end B0198.RamifiedCharacters
