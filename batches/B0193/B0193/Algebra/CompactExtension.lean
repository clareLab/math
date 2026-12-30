module

public import B0193.Statements.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Maps.Proper.Basic

public section

namespace B0193

variable {X Y M : Type} [TopologicalSpace Y] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]

theorem eq_of_open_quotients {x y : M}
    (h : ∀ U : AddSubgroup M, IsOpen (U : Set M) →
      (QuotientAddGroup.mk x : M ⧸ U) = QuotientAddGroup.mk y) : x = y := by
  let H : ClosedAddSubgroup M := ⟨⊥, isClosed_singleton (X := M) (x := 0)⟩
  suffices x - y ∈ H.toAddSubgroup from sub_eq_zero.mp this
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
  apply AddSubgroup.mem_sInf.mpr
  intro U hU
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, h U hU.1, sub_self]

theorem compact_extension (e : X → Y) (he : DenseRange e) (g : X → M)
    (h : ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ f : Y → M ⧸ U,
      Continuous f ∧ ∀ x, f (e x) = QuotientAddGroup.mk (g x)) :
    ∃ F : Y → M, Continuous F ∧ ∀ x, F (e x) = g x := by
  let S := Set.range fun x => (e x, g x)
  have hc : IsClosed (Prod.fst '' closure S) :=
    isClosedMap_fst_of_compactSpace _ isClosed_closure
  have hex : ∀ y, ∃ z, (y, z) ∈ closure S := by
    intro y
    have hs : Set.range e ⊆ Prod.fst '' closure S := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, subset_closure (Set.mem_range_self (f := fun t => (e t, g t)) x), rfl⟩
    obtain ⟨⟨a, z⟩, hz, rfl⟩ := closure_minimal hs hc (he y)
    exact ⟨z, hz⟩
  have hu : ∀ y z w, (y, z) ∈ closure S → (y, w) ∈ closure S → z = w := by
    intro y z w hz hw
    apply eq_of_open_quotients
    intro U ho
    let : DiscreteTopology (M ⧸ U) := QuotientAddGroup.discreteTopology ho
    obtain ⟨f, hf, heq⟩ := h U ho
    have hs : closure S ⊆ {t : Y × M | f t.1 = (QuotientAddGroup.mk t.2 : M ⧸ U)} := by
      apply closure_minimal _ (isClosed_eq (hf.comp continuous_fst)
        (QuotientAddGroup.continuous_mk.comp continuous_snd))
      rintro _ ⟨x, rfl⟩
      exact heq x
    exact (show f y = _ from hs hz).symm.trans (hs hw)
  choose F hF using hex
  refine ⟨F, continuous_of_isClosed_graph ?_, fun x =>
    hu _ _ _ (hF _) (subset_closure ⟨x, rfl⟩)⟩
  suffices Function.graph F = closure S by rw [this]; exact isClosed_closure
  ext ⟨y, z⟩
  change F y = z ↔ _
  exact ⟨fun h => h ▸ hF y, hu y (F y) z (hF y)⟩

end B0193
