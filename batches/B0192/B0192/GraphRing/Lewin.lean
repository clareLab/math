module

public import B0192.GraphRing.PathSpecialization
public import B0192.LocallyIndicable.LocallyCyclic

public section

namespace B0192

universe u

open MulAction

theorem lewinCombination : LewinCombination.{u} := by
  intro G _ T hv hc
  by_cases he : ∃ v w, T.graph.Adj v w
  · obtain ⟨v, w, h⟩ := he
    have hg := locallyCyclicCombination G T (fun x => (hv x).1) hc
    refine ⟨hg, fun K _ X => ?_⟩
    have hh (x : T.V) := X.hasHughesFree_of_restrict _
      ((hv x).isHughesFreeEmbeddable.2 K (X.restrict _))
    choose i hi using hh
    obtain ⟨⟨U, hu⟩, hf⟩ := graphCombination G K T X i hg hi
    have hd := hf U hu
    have hr := CrossedProduct.isSylvesterDomain_treeRing hg hi
    exact ⟨_, hd, hd.2.1, hd.2.2.1, fun B =>
      CrossedProduct.rightRank_le_treeRep_of_adj hi hu hr hd B hv hc h⟩
  apply isLewin_of_locallyElliptic T hv
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  have hh (x y : T.V) : x = y := by
    obtain ⟨p⟩ := T.isTree.connected.preconnected x y
    cases p with
    | nil => rfl
    | cons h _ => exact (he ⟨_, _, h⟩).elim
  exact fun _ _ => ⟨v, fun _ _ => hh _ _⟩

end B0192
