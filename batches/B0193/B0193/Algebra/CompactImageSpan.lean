module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

theorem compact_image_span : Statements.CompactImageSpan := by
  intro p hp G M _ _ _ _ _ _ _ _ _ _ f cf H hH S
  refine Set.Subset.antisymm ?_ Submodule.subset_span
  intro x hx
  change x ∈ Submodule.span (PadicInt p) S at hx
  have hc : IsClosed S := (hH.isCompact.image (continuous_toAdd.comp cf)).isClosed
  induction hx using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨1, H.one_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨g * k, H.mul_mem hg hk, by simp⟩
  | smul a x _ hx =>
    refine PadicInt.denseRange_natCast.induction_on a
      (hc.preimage (continuous_id.smul continuous_const)) ?_
    intro n
    obtain ⟨g, hg, rfl⟩ := hx
    refine ⟨g ^ n, H.pow_mem hg n, ?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    simp

end B0193
