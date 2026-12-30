module

public import B0192.GraphRing.DirectedLimit
public import B0192.GraphRing.LinnellRestriction

@[expose] public section

namespace B0192

universe u

open Filter MulAction

theorem isLocallyIndicable_subgroupOf {G : Type u} [Group G] {N : Subgroup G}
    (hN : IsLocallyIndicable N) (M : Subgroup G) : IsLocallyIndicable (N.subgroupOf M) := by
  let f : N.subgroupOf M →* N :=
    (M.subtype.comp (N.subgroupOf M).subtype).codRestrict N fun g => g.2
  exact isLocallyIndicable_of_injective f
    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : N => (x : G)) h))) hN

theorem eventually_mem_closure_finset {G : Type u} [Group G] (g : G) :
    ∀ᶠ s : Finset G in atTop, g ∈ Subgroup.closure (s : Set G) := by
  classical
  filter_upwards [eventually_ge_atTop ({g} : Finset G)] with s hs
  exact Subgroup.subset_closure (hs (Finset.mem_singleton_self g))

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem graphDescent_of_fg {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, (i v).IsEpic)
    (h : ∀ M : Subgroup G, M.FG → IsSylvesterDomain (X.restrictedTreeRing T i M) ∧
      ∃ V : DivRep (X.restrictedTreeRing T i M), V.IsUniversal ∧
        (X.restrict M).IsLinnell ⊤ ((X.restrict M).treeRep (T.restrict M)
          (X.restrictVertex M T i) V)) :
    IsSylvesterDomain (X.treeRing T i) ∧ X.HasUniqueLinnell ∧
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsLinnell ⊤ (X.treeRep T i U) := by
  classical
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  have he := X.graphDescent_of_eventually H eventually_mem_closure_finset T i hN hi
    (Eventually.of_forall fun s => by
      obtain ⟨hr, V, hv, hl⟩ := h (H s) ((Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩)
      exact ⟨hr, V, hv, X.isLinnell_of_restrict _ hl⟩)
  obtain ⟨U, hu⟩ := he.2.1
  exact ⟨he.1, X.hasUniqueLinnell_of_finiteIndex hN (he.2.2 U hu), he.2⟩

theorem graphCombination_of_fg (hG : IsLocallyIndicable G)
    (hi : ∀ v, (i v).IsEpic)
    (h : ∀ M : Subgroup G, M.FG → IsSylvesterDomain (X.restrictedTreeRing T i M) ∧
      ∃ V : DivRep (X.restrictedTreeRing T i M), V.IsUniversal ∧
        (X.restrict M).IsHughesFree ⊤ ((X.restrict M).treeRep (T.restrict M)
          (X.restrictVertex M T i) V)) :
    IsSylvesterDomain (X.treeRing T i) ∧
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  classical
  apply X.graphCombination_of_eventually (fun s : Finset G => Subgroup.closure (s : Set G))
    eventually_mem_closure_finset T i hG hi
  refine Eventually.of_forall fun s => ?_
  obtain ⟨hr, V, hv, hl⟩ := h _ ((Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩)
  exact ⟨hr, V, hv, X.isHughesFree_of_restrict _ hl⟩

end CrossedProduct

theorem graphCombination_of_finitely_generated
    (h : ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
        IsSylvesterDomain (X.treeRing T i) ∧
          ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsHughesFree ⊤ (X.treeRep T i U)) :
    GraphCombination.{u} := by
  intro G K _ _ T X i hG hi
  refine (X.graphCombination_of_fg (T := T) (i := i) hG (fun v => (hi v).2.2.1) ?_).2
  intro M hm
  let _ : IsMulFG M := hm
  have hM := isLocallyIndicable_of_injective _ M.subtype_injective hG
  exact h M K (T.restrict M) (X.restrict M) (X.restrictVertex M T i) hM
    (X.isHughesFree_restrictVertex M T i hM (fun v => X.isLinnell_of_isHughesFree (hi v)))

end B0192
