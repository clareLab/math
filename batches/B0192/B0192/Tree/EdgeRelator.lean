module

public import B0192.Tree.ComponentCharacters
public import B0192.Tree.EdgeOrbitReduction

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}
  {Δ L : SimpleGraph T.V}

theorem edgeComplement_swap (T : TreeAction G) (x y : T.V) :
    T.edgeComplement y x = T.edgeComplement x y := by
  rw [edgeComplement_eq_deleteEdges, edgeComplement_eq_deleteEdges]
  have he : (fun g : G => s(g • y, g • x)) = fun g : G => s(g • x, g • y) :=
    funext fun _ => Sym2.eq_swap
  rw [he]

theorem detectsCharacters_of_paths (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1)
    (R : Set G) (hr : ∀ k ∈ R, ∃ v, k ∈ T.componentStabilizer x y v)
    (w : G) (hw : DetectsCharacters (insert w R)) (hn : w ≠ 1)
    (hd : Δ ≤ T.graph)
    (hx : (Δ.deleteEdges {s(x, y)}).Reachable x (w • x))
    (hy : (Δ.deleteEdges {s(y, x)}).Reachable y (w⁻¹ • y))
    (hs : ∀ v, DetectsCharacters
      ((T.componentStabilizer x y v).subtype ⁻¹' Group.conjugatesOfSet R) →
        ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable v (g • v) → g = 1) :
    ∀ v, DetectsCharacters ((T.componentStabilizer x y v).subtype ⁻¹' Group.conjugatesOfSet R) := by
  obtain ⟨hb, ha⟩ := detectsCharacters_of_edge_complement (T := T) h ht R hr w hw
  apply ha
  rcases hb with hh | hh
  · obtain ⟨g, hg⟩ := reachable_smul_of_exit (T := T) hd (hs x hh) hn hx
    have hu := hg.mono (show Δ ⊓ T.edgeComplement x y ≤ _ from inf_le_right)
    have hv := hu.map
      (⟨fun z => g⁻¹ • z, T.edgeComplement_smul x y g⁻¹⟩ :
        T.edgeComplement x y →g T.edgeComplement x y)
    refine ⟨g⁻¹, ?_⟩
    change (T.edgeComplement x y).Reachable (g⁻¹ • x) (g⁻¹ • g • y) at hv
    rwa [inv_smul_smul] at hv
  have hh' := hs y hh
  rw [← T.edgeComplement_swap x y] at hh'
  obtain ⟨g, hg⟩ := reachable_smul_of_exit (T := T) hd hh' (inv_ne_one.mpr hn) hy
  rw [T.edgeComplement_swap x y] at hg
  exact ⟨g, hg.symm.mono inf_le_right⟩

theorem edge_relator_reduction (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1)
    (R : Set G) (hr : ∀ k ∈ R, ∃ v, k ∈ T.componentStabilizer x y v)
    (w : G) (hw : DetectsCharacters (insert w R)) (hp : ∀ b : G, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n)
    (hd : Δ ≤ T.graph) (hi : ∀ g : G, ∀ {v z}, Δ.Adj v z → Δ.Adj (g • v) (g • z))
    (hx : (Δ.deleteEdges {s(x, y)}).Reachable x (w • x))
    (hy : (Δ.deleteEdges {s(y, x)}).Reachable y (w⁻¹ • y))
    (hl : L ≤ Δ) (hj : ∀ g : G, ∀ {v z}, L.Adj v z → L.Adj (g • v) (g • z))
    (hn : ¬ L.Reachable x (w • x)) (U : Subgroup G) (hu : w ∈ U)
    (hs : ∀ v, DetectsCharacters
      ((T.componentStabilizer x y v).subtype ⁻¹' Group.conjugatesOfSet R) →
        T.componentStabilizer x y v ≤ U ∧
        ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable v (g • v) → g = 1) :
    U = ⊤ ∧ ∀ v, ∀ g : G, L.Reachable v (g • v) → g = 1 := by
  have hne : w ≠ 1 := fun he => hp 1 2 le_rfl (he.trans (one_pow _).symm)
  have hc := detectsCharacters_of_paths (T := T) h ht R hr w hw hne hd hx hy
    (fun v hv => (hs v hv).2)
  have hf := fun v => (hs v (hc v)).2
  obtain ⟨_, _, _, hg⟩ := exists_generator_of_edge_orbit (T := T) hd hi (hf x) hne hp hx
  exact ⟨hg U (hs x (hc x)).1 hu,
    trivial_stabilizers_of_nonpower (T := T) hd hi hf hne hp hx hl hj hn⟩

end B0192.TreeAction
