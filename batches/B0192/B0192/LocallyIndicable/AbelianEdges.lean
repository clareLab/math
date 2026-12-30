module

public import B0192.LocallyIndicable.CompatibleCharacters
public import B0192.LocallyIndicable.Combination
public import B0192.Tree.FiniteQuotient

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

theorem exists_character_of_abelian_edges [IsMulFG G] [Nontrivial G]
    (hv : ∀ x : T.V, IsResiduallyFree (stabilizer G x))
    (he : ∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a) :
    ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ := by
  classical
  obtain ⟨W, hw, hc, F, hF, _⟩ := T.exists_subtree_hasFiniteQuotient
  let U := T.subtree W hw hc
  have hs (x : U.V) : stabilizer G x = stabilizer G (T.ofSubtree x : T.V) :=
    SetLike.ext (T.mem_stabilizer_subtree_iff x)
  obtain ⟨R, hR, hcov⟩ := U.exists_representativeTree ⟨F, fun x => by
    obtain ⟨g, hg⟩ := hF x
    exact ⟨g⁻¹, _, hg, (inv_smul_smul g x).symm⟩⟩
  by_cases hE : U.EdgesCovered R
  swap
  · exact U.exists_surjective_of_not_edgesCovered hR hcov hE
  have hn : ∃ x ∈ R, stabilizer G x ≠ ⊥ := by
    by_contra! h
    apply top_ne_bot (α := Subgroup G)
    rw [← U.closure_stabilizers_eq_top hR hE, Subgroup.closure_eq_bot_iff]
    intro g hg
    obtain ⟨y, hy, hgy⟩ := Set.mem_iUnion₂.mp hg
    rw [h y hy] at hgy
    exact hgy
  have hv' (x : U.V) : IsResiduallyFree (stabilizer G x) := by
    rw [hs]
    exact hv _
  have he' (x y : U.V) (h : U.graph.Adj x y) :
      ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a := by
    rw [hs, hs]
    exact he _ _ ((T.subtree_adj_iff _ _).mp h)
  obtain ⟨c, h₁, h₂, x, hx, g, hg, hz⟩ :=
    exists_compatible_characters (stabilizer G) U.isTree.isAcyclic hv' he' R hn
  obtain ⟨φ, hφ⟩ := U.exists_monoidHom_of_representatives hR hcov hE c h₁ h₂
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  refine exists_surjective_of_isAddOn_top S hS (fun a => (φ a).toAdd) ?_ g ?_
  · intro a _ b _
    simp only [map_mul, toAdd_mul]
  simp only [hφ x hx g hg]
  exact hz

theorem locallyIndicable_of_abelian_edges (hv : ∀ x : T.V, IsResiduallyFree (stabilizer G x))
    (he : ∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a) : IsLocallyIndicable G := by
  intro H hn hf
  let _ := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  let _ : IsMulFG H := hf
  refine (T.restrict H).exists_character_of_abelian_edges (fun v =>
    (hv v).of_injective _ (stabilizerInclusion_injective T H v)) ?_
  intro x y h a b
  change T.V at x y
  let i (a : ↥(stabilizer H x ⊓ stabilizer H y)) : ↥(stabilizer G x ⊓ stabilizer G y) :=
    ⟨a.val.val, a.2.1, a.2.2⟩
  have heq := congrArg Subtype.val (he x y h (i a) (i b))
  exact Subtype.ext (Subtype.ext heq)

end B0192.TreeAction
