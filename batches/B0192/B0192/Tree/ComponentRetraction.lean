module

public import B0192.Tree.CocycleExtension
public import B0192.Tree.EdgeComplement
public import B0192.Tree.OrbitCocycle
public import Mathlib.GroupTheory.Finiteness

public section

namespace B0192.TreeAction

open SimpleGraph MulAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}

theorem exists_component_retraction (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1) (o : T.V) :
    ∃ r : G →* T.componentStabilizer x y o,
      (∀ k : T.componentStabilizer x y o, r k.val = k) ∧
      ∀ v, (¬ ∃ g : G, (T.edgeComplement x y).Reachable (g • o) v) →
        T.componentStabilizer x y v ≤ r.ker := by
  let _ := T.componentAction x y
  let c := (T.edgeComplement x y).connectedComponentMk
  obtain ⟨F, hm, ho, hz⟩ := exists_stabilizer_cocycle G (c o)
  have hc (a b) (hab : T.graph.Adj a b) (ha : ¬ ∃ g : G, g • x = a ∧ g • y = b)
      (hb : ¬ ∃ g : G, g • x = b ∧ g • y = a) (g : G) : F g (c a) = F g (c b) := by
    have hh : (T.edgeComplement x y).Adj a b := ⟨hab, ha, hb⟩
    exact congrArg (F g) (ConnectedComponent.sound hh.reachable)
  obtain ⟨r, p, hp, he, hr⟩ := exists_cocycle_extension (T := T) h ht
    (fun g v => F g (c v)) (fun g k v => hm g k (c v)) hc o
  have hd (v : T.V) (k : G) (hk : k ∈ T.componentStabilizer x y v) :
      p v * F k (c v) = r k * p v := by
    have hh := hr k v
    rw [T.edgeComplement_const x y p (fun a b ha => he a b ha.1 ha.2.1 ha.2.2)
      ((T.mem_componentStabilizer x y v k).mp hk)] at hh
    exact hh
  refine ⟨r, ?_, ?_⟩
  · intro k
    have hh := hd o k.val k.2
    rw [hp, ho k, one_mul, mul_one] at hh
    exact hh.symm
  intro v hv k hk
  have hn : c v ∉ orbit G (c o) := by
    intro heq
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp heq
    exact hv ⟨g, ConnectedComponent.exact hg⟩
  have hh := hd v k hk
  rw [hz _ hn, mul_one] at hh
  have hr' : r k = 1 := mul_right_cancel (hh.symm.trans (one_mul _).symm)
  exact MonoidHom.mem_ker.mpr hr'

theorem componentStabilizer_fg [IsMulFG G] (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1) (o : T.V) :
    (T.componentStabilizer x y o).FG := by
  obtain ⟨r, hr, _⟩ := exists_component_retraction (T := T) h ht o
  exact IsMulFG.of_surjective r (fun k => ⟨k.val, hr k⟩)

end B0192.TreeAction
