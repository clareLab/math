module

public import B0192.Tree.StabilizerRepresentation
public import B0192.Tree.QuotientAction

public section

namespace B0192.TreeAction.StabilizerQuotient

open MulAction

universe u

variable {P G : Type u} [Group P] [Group G] {T : TreeAction P} (D : T.StabilizerQuotient)
  (q : P →* G)

theorem ker_inf_stabilizer (hn : q.ker = Subgroup.normalClosure {g | ∃ v, g ∈ D.N v})
    (x : T.V) : q.ker ⊓ stabilizer P x = D.N x := by
  obtain ⟨f, hf⟩ := D.exists_stabilizer_representation x
  have hl : q.ker ≤ f.ker := by
    rw [hn]
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨v, hg⟩
    exact (hf v g (D.le v hg)).mpr hg
  refine le_antisymm (fun g hg => (hf x g hg.2).mp (hl hg.1)) (le_inf ?_ (D.le x))
  rw [hn]
  exact fun g hg => Subgroup.subset_normalClosure ⟨x, hg⟩

theorem free_kernel_on_edges (hn : q.ker = Subgroup.normalClosure {g | ∃ v, g ∈ D.N v}) :
    ∀ x y, T.graph.Adj x y → ∀ g : q.ker, g.val • x = x → g.val • y = y → g = 1 := by
  intro x y he g hx hy
  refine Subtype.ext (D.edge x y he g.val ?_ hy)
  rw [← D.ker_inf_stabilizer q hn]
  exact ⟨g.2, hx⟩

theorem exists_quotient_action (hq : Function.Surjective q)
    (hn : q.ker = Subgroup.normalClosure {g | ∃ v, g ∈ D.N v}) :
    ∃ (U : TreeAction G) (p : T.V → U.V), Function.Surjective p ∧
      (∀ a x, p (a • x) = q a • p x) ∧
      (∀ x y, T.graph.Adj x y → U.graph.Adj (p x) (p y)) ∧
      ∀ x, stabilizer G (p x) = (stabilizer P x).map q ∧
        (q.comp (stabilizer P x).subtype).ker = (D.N x).subgroupOf (stabilizer P x) := by
  let S := {g | ∃ v, g ∈ D.N v}
  choose v hv using fun g : S => g.2
  have hs : Set.range (Subtype.val : S → P) = S := by
    ext g
    exact ⟨fun ⟨z, he⟩ => he ▸ z.2, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  have hh := T.closure_fixedPoints_of_normalClosure q (Subtype.val : S → P) v
    (by rw [hs]; exact hn) (fun g => D.le _ (hv g))
  obtain ⟨U, p, hp, he, ha, ht⟩ := T.exists_orbit_tree q hq hh
  refine ⟨U, p, hp, he, ha, fun x => ⟨ht x, ?_⟩⟩
  ext g
  change g.val ∈ q.ker ↔ g.val ∈ D.N x
  rw [← D.ker_inf_stabilizer q hn, Subgroup.mem_inf]
  exact ⟨fun h => ⟨h, g.2⟩, And.left⟩


end B0192.TreeAction.StabilizerQuotient
