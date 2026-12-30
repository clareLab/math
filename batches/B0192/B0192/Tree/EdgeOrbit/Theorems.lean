module

public import B0192.Tree.EdgeOrbitReduction

public section

namespace B0192

universe u

theorem nonpowerEdgeOrbit : NonpowerEdgeOrbit.{u} := by
  intro G _ T D x y w hd hi _ hp
  dsimp only
  rw [← T.edgeComplement_eq_deleteEdges x y]
  intro ht hq
  have hw : w ≠ 1 := fun he => hp 1 2 le_rfl (he.trans (one_pow _).symm)
  obtain ⟨a, he, ha, hu⟩ :=
    TreeAction.exists_generator_of_edge_orbit (T := T) hd hi (ht x) hw hp hq
  refine ⟨?_, ?_, fun _ hl hj hn =>
    TreeAction.trivial_stabilizers_of_nonpower (T := T) hd hi ht hw hp hq hl hj hn⟩
  · rcases he with h | h
    · exact Or.inl (h.symm ▸ ha)
    exact Or.inr (by rw [h, inv_inv]; exact ha)
  intro U hU hm
  exact hu U (fun g hg => hU g ((T.mem_componentStabilizer x y x g).mp hg).symm) hm


end B0192
