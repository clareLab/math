module

public import B0192.GraphRing.LocalLinnell
public import B0192.GraphRing.Limit
public import B0192.GraphRing.Uniqueness
public import B0192.Sylvester.Derivation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Filter MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {J : Type u} {l : Filter J} (H : J → Subgroup G) (hh : ∀ g, ∀ᶠ j in l, g ∈ H j)
  (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))

include hh in
theorem eventually_le_of_fg {M : Subgroup G} (hm : M.FG) :
    ∀ᶠ j in l, M ≤ H j := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff M).mp hm
  let := hs.fintype
  have he : ∀ᶠ j in l, ∀ x : s, (x : G) ∈ H j := eventually_all.mpr fun x => hh x
  exact he.mono fun j hj => (Subgroup.closure_le _).mpr fun x hx => hj ⟨x, hx⟩

theorem columnRank_of_isLinnell {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
    {M L : Subgroup G} {B : DivRep (X.sub M)} {C : DivRep (X.sub L)}
    (hm : M ≤ L) (hb : X.IsLinnell M B) (hc : X.IsLinnell L C)
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β (X.sub M)) :
    columnRank (A.map B.map) =
      columnRank (A.map (C.map.comp (Subring.inclusion (X.sub_mono hm)))) := by
  obtain ⟨e, he, -⟩ := X.existsUnique_ringEquiv_of_isLinnell hN hb
    (X.isLinnell_coefficientRep hm hc)
  have heq : (A.map B.map).map e.toRingHom = A.map (X.coefficientRep C hm).map := by
    ext a b
    exact he _
  exact (columnRank_map e.toRingHom (A.map B.map)).symm.trans
    ((congrArg columnRank heq).trans (X.columnRank_coefficientRep C hm A))

include hh in
theorem graphDescent_of_eventually [l.NeBot] {N : Subgroup G} [N.FiniteIndex]
    (hN : IsLocallyIndicable N)
    (hi : ∀ v, (i v).IsEpic)
    (hs : ∀ᶠ j in l, IsSylvesterDomain (X.restrictedTreeRing T i (H j)) ∧
      ∃ V : DivRep (X.restrictedTreeRing T i (H j)), V.IsUniversal ∧
        X.IsLinnell (H j) (V.comp (X.restrictedTreeMap T i (H j)))) :
    IsSylvesterDomain (X.treeRing T i) ∧
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsLinnell ⊤ (X.treeRep T i U) := by
  have hr := X.isSylvesterDomain_treeRing_of_eventually H hh T i hi (hs.mono fun _ h => h.1)
  obtain ⟨U, hu, -⟩ := sylvesterUniversal _ hr
  refine ⟨hr, ⟨U, hu⟩, fun D hd =>
    X.isLinnell_of_fg_coefficientRep (X.isEpic_treeRep T i hi hd.2.1) ?_⟩
  intro M hm hfg
  have hle := eventually_le_of_fg H hh hfg
  obtain ⟨a, ha, _, V, _, hv⟩ := (hle.and hs).exists
  have hb := X.isLinnell_coefficientRep ha hv
  refine X.isLinnell_coefficientRep_of_rank hb hm ?_
  intro n A
  obtain ⟨j, hj, he, hrj, W, hw, hW⟩ :=
    (hle.and ((X.eventually_innerRank_restrictedTreeMap H hh T i hi A).and hs)).exists
  have h₁ := hw.columnRank_rectangular hrj
    (A.map ((X.restrictedTreeMap T i (H j)).comp (Subring.inclusion (X.sub_mono hj))))
  have h₂ := hd.columnRank_rectangular hr (A.map ((X.treeRingOf T i).comp (X.sub M).subtype))
  exact (X.columnRank_of_isLinnell hN hj hb hW A).trans (h₁.trans ((he hj).trans h₂.symm))

include hh in
theorem graphCombination_of_eventually [l.NeBot] (hG : IsLocallyIndicable G)
    (hi : ∀ v, (i v).IsEpic)
    (hs : ∀ᶠ j in l, IsSylvesterDomain (X.restrictedTreeRing T i (H j)) ∧
      ∃ V : DivRep (X.restrictedTreeRing T i (H j)), V.IsUniversal ∧
        X.IsHughesFree (H j) (V.comp (X.restrictedTreeMap T i (H j)))) :
    IsSylvesterDomain (X.treeRing T i) ∧
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hG
  have h := X.graphDescent_of_eventually H hh T i ht hi (hs.mono fun _ h => by
    obtain ⟨hr, V, hv, hV⟩ := h
    exact ⟨hr, V, hv, X.isLinnell_of_isHughesFree hV⟩)
  exact ⟨h.1, h.2.1, fun U hu => X.isHughesFree_of_isLinnell ht (h.2.2 U hu)⟩

end B0192.CrossedProduct
