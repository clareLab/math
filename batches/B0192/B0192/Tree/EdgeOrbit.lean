module

public import B0192.Tree.EdgePartition
public import B0192.Tree.FiniteQuotient
public import B0192.GraphRing.ReducedPath

@[expose] public section

noncomputable section

namespace B0192.TreeAction

open MulAction

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

abbrev EdgeOrbit := {p : T.V × T.V // T.graph.Adj p.1 p.2 ∧ T.edgeRep p.1 p.2 = p}

abbrev OrientedEdge := T.EdgeOrbit × Bool

def source (a : T.OrientedEdge) : T.V := if a.2 then a.1.val.2 else a.1.val.1

abbrev reverse (a : T.OrientedEdge) : T.OrientedEdge := (a.1, !a.2)

theorem reverse_reverse (a : T.OrientedEdge) : T.reverse (T.reverse a) = a := by
  simp [reverse]

theorem source_adj (a : T.OrientedEdge) : T.graph.Adj (T.source a) (T.source (T.reverse a)) := by
  rcases a with ⟨e, _ | _⟩
  · exact e.2.1
  · exact e.2.1.symm

theorem edgeRep_source (a : T.OrientedEdge) :
    T.edgeRep (T.source a) (T.source (T.reverse a)) = a.1.val := by
  rcases a with ⟨e, _ | _⟩
  · exact e.2.2
  · exact (T.edgeRep_comm _ _).trans e.2.2

theorem orientedEdge_unique (a b : T.OrientedEdge) (g : G) (h : g • T.source a = T.source b)
    (k : g • T.source (T.reverse a) = T.source (T.reverse b)) : a = b := by
  have he : a.1 = b.1 := by
    apply Subtype.ext
    rw [← T.edgeRep_source a, ← T.edgeRep_source b, ← T.edgeRep_smul g, h, k]
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  change a = b at he
  subst b
  cases i <;> cases j
  · rfl
  · exact (T.no_inversion g a.2.1 h k).elim
  · exact (T.no_inversion g a.2.1.symm h k).elim
  · rfl

theorem exists_orientedEdge (x y : T.V) (h : T.graph.Adj x y) :
    ∃ (a : T.OrientedEdge) (g : G), g • T.source a = x ∧ g • T.source (T.reverse a) = y := by
  have hm : T.edgeRep x y ∈ orbit G (x, y) ∪ orbit G (y, x) := Set.Nonempty.some_mem _
  have hh : T.graph.Adj (T.edgeRep x y).1 (T.edgeRep x y).2 := by
    rcases hm with hm | hm
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      rw [← hg]
      exact T.map_adj g h
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      rw [← hg]
      exact T.map_adj g h.symm
  let e : T.EdgeOrbit := ⟨_, hh, T.edgeRep_idem x y⟩
  rcases hm with hm | hm
  · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
    exact ⟨(e, false), g⁻¹, inv_smul_eq_iff.mpr (congrArg Prod.fst hg).symm,
      inv_smul_eq_iff.mpr (congrArg Prod.snd hg).symm⟩
  · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
    exact ⟨(e, true), g⁻¹, inv_smul_eq_iff.mpr (congrArg Prod.snd hg).symm,
      inv_smul_eq_iff.mpr (congrArg Prod.fst hg).symm⟩

theorem finite_edgeOrbit (h : T.HasFiniteQuotient) : Finite T.EdgeOrbit := by
  obtain ⟨F, -, hf⟩ := h
  let f (z : F × F) := T.edgeRep z.1 z.2
  have hh (e : T.EdgeOrbit) : e.val ∈ Set.range f := by
    obtain ⟨g, hx, hy⟩ := hf _ _ e.2.1
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), (T.edgeRep_smul g _ _).trans e.2.2⟩
  exact Finite.of_injective (fun e => (⟨_, hh e⟩ : Set.range f))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Set.range f => z.val) h))

abbrev orbitGraph : InvolutiveGraph.{u} where
  V := T.V
  A := T.OrientedEdge
  src a := orbitRep G (T.source a)
  rev := T.reverse
  rev_rev := T.reverse_reverse

end B0192.TreeAction

end
