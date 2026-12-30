module

public import B0193.Algebra.CompactNakayama
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open Submodule

theorem closed_generation : Statements.ClosedGeneration := by
  intro p hp R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D J hd hf
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := PadicInt p) (M := M ⧸ D)
  choose v hv using fun i => D.mkQ_surjective (s i)
  have he : D ⊔ span (PadicInt p) (Set.range v) = ⊤ := by
    rw [← map_mkQ_eq_top, map_span, ← Set.range_comp, show D.mkQ ∘ v = s from funext hv]
    exact hs
  let N := span R (Set.range v)
  have hn : N.FG := fg_span (Set.finite_range v)
  have hc : IsClosed (N : Set M) := (isCompact_of_fg hn).isClosed
  let H : ClosedAddSubgroup M := ⟨N.toAddSubgroup, hc⟩
  have ht : N = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    change x ∈ H.toAddSubgroup
    rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
    apply AddSubgroup.mem_sInf.mpr
    intro U hU
    obtain ⟨W, hw, hle⟩ := open_submodule (R := R) U hU.1
    have ho : IsOpen ((N ⊔ W : Submodule R M) : Set M) :=
      AddSubgroup.isOpen_mono (H₁ := W.toAddSubgroup)
        (H₂ := (N ⊔ W).toAddSubgroup) (show W ≤ N ⊔ W from le_sup_right) hw
    let L := N ⊔ W ⊔ J
    have hl : IsClosed (L : Set M) := L.toAddSubgroup.isClosed_of_isOpen
      (AddSubgroup.isOpen_mono (H₁ := (N ⊔ W).toAddSubgroup)
        (H₂ := L.toAddSubgroup) (show N ⊔ W ≤ L from le_sup_left) ho)
    have hdl : (D : Set M) ⊆ L := hd.trans
      (closure_minimal (show J ≤ L from le_sup_right) hl)
    have htop : N ⊔ W = ⊤ := by
      apply eq_top_of_open _ ho
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (he.ge (mem_top (x := y)))
      exact L.add_mem (hdl ha) (mem_sup_left (mem_sup_left
        (show b ∈ N from span_le_restrictScalars (PadicInt p) R (Set.range v) hb)))
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp
      (show x ∈ N ⊔ W by rw [htop]; exact mem_top)
    exact U.add_mem (hU.2 ha) (hle hb)
  exact ⟨ht ▸ hn⟩

end B0193
