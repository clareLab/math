module

public import B0192.GraphRing.FiniteGeneration
public import B0192.GraphRing.Injectivity

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G]

theorem exists_normal_subgroup_separating_cosets {M : Subgroup G}
    (hM : ∀ x : G, x ∉ M → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ M ⊔ N)
    {ι : Type*} (g : ι → G) (hg : ∀ a b, g a * (g b)⁻¹ ∈ M → a = b) (s : Finset (ι × ι)) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∀ p ∈ s, g p.1 * (g p.2)⁻¹ ∈ M ⊔ N → p.1 = p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, inferInstance, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨N, hn, hf, he⟩ := ih
    by_cases h : p.1 = p.2
    · refine ⟨N, hn, hf, fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact fun _ => h
      · exact he a ha
    obtain ⟨Q, hq, hk, hh⟩ := hM _ (fun hx => h (hg p.1 p.2 hx))
    refine ⟨N ⊓ Q, inferInstance, inferInstance, fun a ha hx => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (hh ((sup_le_sup_left (inf_le_right : N ⊓ Q ≤ Q) M) hx)).elim
    · exact he a ha ((sup_le_sup_left (inf_le_left : N ⊓ Q ≤ N) M) hx)

variable (X : CrossedProduct K G) {T : TreeAction G}
  {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} {U : DivRep (X.treeRing T i)}

theorem independentCosets_of_separable (hi : ∀ v, X.IsLinnell _ (i v))
    (hR : IsSylvesterDomain (X.treeRing T i)) (hU : U.IsUniversal)
    {M : Subgroup G}
    (hM : ∀ x : G, x ∉ M → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ M ⊔ N) :
    X.IndependentCosets (X.treeRep T i U) M := by
  intro n g hg
  obtain ⟨N, hn, hf, hd⟩ := exists_normal_subgroup_separating_cosets hM
    (fun a => (g a : G)) hg Finset.univ
  exact X.linearIndependent_of_finiteQuotient le_top
    (X.independentCosets_of_isUniversal hi hR hU N) g
    fun a b => hd (a, b) (Finset.mem_univ _)

theorem isLinnell_of_subgroupSeparability
    (hG : ∀ M : Subgroup G, M.FG → ∀ x : G, x ∉ M →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ M ⊔ N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i))
    (hU : U.IsUniversal) : X.IsLinnell ⊤ (X.treeRep T i U) := by
  have hh (M : Subgroup G) : X.IndependentCosets (X.treeRep T i U) M :=
    X.independentCosets_of_fg _ le_top fun P _ hp =>
      X.independentCosets_of_separable hi hR hU (hG P hp)
  exact ⟨X.injective_of_independentCosets_bot (hh ⊥),
    X.isEpic_treeRep T i (fun v => (hi v).2.1) hU.2.1, fun M _ => hh M⟩

theorem graphCombination_of_subgroupSeparability
    (hG : ∀ M : Subgroup G, M.FG → ∀ x : G, x ∉ M →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ M ⊔ N)
    (hl : IsLocallyIndicable G) (hi : ∀ v, X.IsHughesFree _ (i v))
    (hR : IsSylvesterDomain (X.treeRing T i)) :
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  obtain ⟨V, hV, -⟩ := sylvesterUniversal _ hR
  refine ⟨⟨V, hV⟩, fun U hU => X.isHughesFree_of_isLinnell ?_
    (X.isLinnell_of_subgroupSeparability hG (fun v => X.isLinnell_of_isHughesFree (hi v)) hR hU)⟩
  exact isLocallyIndicable_of_injective (⊤ : Subgroup G).subtype
    (Subgroup.subtype_injective _) hl

end B0192.CrossedProduct
