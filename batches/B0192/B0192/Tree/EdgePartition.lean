module

public import B0192.GraphRing.EdgeVariation
public import B0192.Tree.Extension

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

theorem edgeRep_idem (a b : T.V) :
    T.edgeRep (T.edgeRep a b).1 (T.edgeRep a b).2 = T.edgeRep a b := by
  have he : T.edgeRep a b ∈ orbit G (a, b) ∪ orbit G (b, a) := Set.Nonempty.some_mem _
  rcases he with he | he
  · obtain ⟨g, hg⟩ := mem_orbit_iff.mp he
    exact (congrArg (fun p => T.edgeRep p.1 p.2) hg).symm.trans (T.edgeRep_smul g a b)
  · obtain ⟨g, hg⟩ := mem_orbit_iff.mp he
    exact (congrArg (fun p => T.edgeRep p.1 p.2) hg).symm.trans
      ((T.edgeRep_smul g b a).trans (T.edgeRep_comm b a))

theorem exists_edgePartition {κ : Type} [Fintype κ] (y z : κ → T.V)
    (hy : ∀ b, y b = z b ∨ T.graph.Adj (y b) (z b)) :
    ∃ (I : Type u) (_ : Finite I) (ι : I → Type) (_ : ∀ i, Finite (ι i))
      (e : (Σ i, ι i) ≃ κ) (v w : I → T.V) (s : ∀ i, ι i → G),
      T.IsEdgeTransversal v w ∧ ∀ i b,
        (s i b • v i = y (e ⟨i, b⟩) ∧ s i b • w i = z (e ⟨i, b⟩)) ∨
        (s i b • v i = z (e ⟨i, b⟩) ∧ s i b • w i = y (e ⟨i, b⟩)) := by
  let r (b : κ) := T.edgeRep (y b) (z b)
  let I := Set.range r
  let f : κ → I := fun b => ⟨_, Set.mem_range_self b⟩
  let ι (i : I) := {b // f b = i}
  let v (i : I) := i.val.1
  let w (i : I) := i.val.2
  have hr (i : I) : T.edgeRep (v i) (w i) = i.val := by
    obtain ⟨b, hb⟩ := i.2
    unfold v w
    rw [← hb]
    exact T.edgeRep_idem _ _
  have hs (i : I) (b : ι i) : ∃ g : G,
      (g • v i = y b ∧ g • w i = z b) ∨ (g • v i = z b ∧ g • w i = y b) := by
    have hm : r b ∈ orbit G (y b, z b) ∪ orbit G (z b, y b) := Set.Nonempty.some_mem _
    rw [show r b = i.val from congrArg Subtype.val b.2] at hm
    rcases hm with hm | hm
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      exact ⟨g⁻¹, Or.inl ⟨inv_smul_eq_iff.mpr (congrArg Prod.fst hg).symm,
        inv_smul_eq_iff.mpr (congrArg Prod.snd hg).symm⟩⟩
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      exact ⟨g⁻¹, Or.inr ⟨inv_smul_eq_iff.mpr (congrArg Prod.fst hg).symm,
        inv_smul_eq_iff.mpr (congrArg Prod.snd hg).symm⟩⟩
  choose s hs' using hs
  have ht : T.IsEdgeTransversal v w := by
    constructor
    · intro i
      obtain ⟨b, hb⟩ := i.2
      have h : f b = i := Subtype.ext hb
      rcases hs' i ⟨b, h⟩ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rcases hy b with h' | h'
        · exact Or.inl (MulAction.injective _ (h₁.trans (h'.trans h₂.symm)))
        · exact Or.inr (T.adj_of_smul (by rw [h₁, h₂]; exact h'))
      · rcases hy b with h' | h'
        · exact Or.inl (MulAction.injective _ (h₁.trans (h'.symm.trans h₂.symm)))
        · exact Or.inr (T.adj_of_smul (by rw [h₁, h₂]; exact h'.symm))
    · intro i j _ g h
      apply Subtype.ext
      rw [← hr i, ← hr j, ← T.edgeRep_smul g (v i) (w i)]
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, T.edgeRep_comm]
  exact ⟨I, Set.finite_range r, ι, fun _ => inferInstance, Equiv.sigmaFiberEquiv f,
    v, w, s, ht, hs'⟩

end B0192.TreeAction
