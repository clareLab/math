module

public import B0192.Tree.ComponentCharacter

public section

namespace B0192.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}

theorem detectsCharacters_of_edge_complement (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1)
    (R : Set G) (hr : ∀ k ∈ R, ∃ v, k ∈ T.componentStabilizer x y v)
    (w : G) (hw : DetectsCharacters (insert w R)) :
    let P := fun v => DetectsCharacters
      ((T.componentStabilizer x y v).subtype ⁻¹' Group.conjugatesOfSet R)
    (P x ∨ P y) ∧ ((∃ a : G, (T.edgeComplement x y).Reachable (a • x) y) → ∀ v, P v) := by
  intro P
  have hd (ha : ∃ a : G, (T.edgeComplement x y).Reachable (a • x) y) (v) : P v := by
    obtain ⟨α, ⟨a, hn⟩, he⟩ := exists_edge_character (T := T) h ha
    have hu (k) (hk : k ∈ R) : α k = 1 := by
      obtain ⟨u, hh⟩ := hr k hk
      exact he u hh
    by_contra hp
    obtain ⟨β, hb, ⟨b, hm, ht'⟩, _⟩ := exists_component_character (T := T) h ht R hr v hp
    exact ht' (hw.dependent α β hu hb a hn b (he v hm))
  refine ⟨?_, hd⟩
  by_cases ha : ∃ a : G, (T.edgeComplement x y).Reachable (a • x) y
  · exact Or.inl (hd ha x)
  by_contra! hn
  obtain ⟨α, hu, ⟨a, _, hm⟩, he⟩ := exists_component_character (T := T) h ht R hr x hn.1
  obtain ⟨β, hb, ⟨b, hk, ht'⟩, _⟩ := exists_component_character (T := T) h ht R hr y hn.2
  exact ht' (hw.dependent α β hu hb a hm b (he y ha hk))


end B0192.TreeAction
