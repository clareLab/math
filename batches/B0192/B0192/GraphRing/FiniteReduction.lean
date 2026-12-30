module

public import B0192.GraphRing.Ultraproduct
public import B0192.GraphRing.Subtree

@[expose] public section

namespace B0192

universe u

open Filter MulAction

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T : TreeAction G} {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
  {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} (hi : ∀ v, X.IsLinnell _ (i v))

include hi hN

theorem exists_universal_of_subtree [IsMulFG G]
    (h : ∀ S : TreeAction G, S.HasFiniteQuotient →
      ∀ j : ∀ w : S.V, DivRep (X.sub (stabilizer G w)), (∀ w, X.IsLinnell _ (j w)) →
        ∃ U : DivRep (X.treeRing S j), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep S j U)) :
    ∃ V : DivRep (X.treeRing T i), V.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i V) := by
  obtain ⟨W, hW, hc, hf⟩ := T.exists_subtree_hasFiniteQuotient
  let S := T.subtree W hW hc
  have hex (w : S.V) : ∃ d : DivRep (X.sub (stabilizer G w)), X.IsLinnell _ d := by
    have he : stabilizer G w = stabilizer G (T.ofSubtree w : T.V) :=
      Subgroup.ext (T.mem_stabilizer_subtree_iff w)
    rw [he]
    exact ⟨_, hi _⟩
  choose j hj using hex
  obtain ⟨e, he, -⟩ := X.exists_equiv_subtree hN hi W hW hc j hj
  obtain ⟨U, hu, hl⟩ := h S hf j hj
  refine ⟨_, hu.comp_equiv e, X.isLinnell_of_ringEquiv hl (RingEquiv.refl U.D) ?_⟩
  exact fun s => congrArg U.map (he s).symm

theorem exists_universal_of_finite_actions
    (h : ∀ (M : Subgroup G), M.FG → ∀ S : TreeAction M, S.HasFiniteQuotient →
      ∀ j : ∀ w : S.V, DivRep ((X.restrict M).sub (stabilizer M w)),
        (∀ w, (X.restrict M).IsLinnell _ (j w)) →
          ∃ U : DivRep ((X.restrict M).treeRing S j), U.IsUniversal ∧
            (X.restrict M).IsLinnell ⊤ ((X.restrict M).treeRep S j U)) :
    ∃ V : DivRep (X.treeRing T i), V.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i V) := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset G))
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  have hh (g : G) : ∀ᶠ s in l, g ∈ H s :=
    (eventually_mem_closure_finset g).filter_mono (Ultrafilter.of_le _)
  apply X.exists_universal_treeRep_of_ultraproduct l H hh hN T i (fun v => (hi v).2.1)
  intro s
  have hm : (H s).FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩
  let _ : IsMulFG (H s) := hm
  obtain ⟨V, hv, hl⟩ := (X.restrict (H s)).exists_universal_of_subtree
    (T := T.restrict (H s)) (i := X.restrictVertex (H s) T i)
    (isLocallyIndicable_subgroupOf hN (H s)) (X.isLinnell_restrictVertex (H s) T i hi) (h _ hm)
  exact ⟨V, hv, X.isLinnell_of_restrict _ hl⟩

end CrossedProduct

theorem graphCombination_iff_finiteQuotient : GraphCombination.{u} ↔
    ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
        ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsHughesFree ⊤ (X.treeRep T i U) := by
  constructor
  · intro h G K _ _ _ T X i _ hG hi
    obtain ⟨⟨U, hu⟩, hf⟩ := h G K T X i hG hi
    exact ⟨U, hu, hf U hu⟩
  intro h
  apply graphCombination_of_exists
  intro G K _ _ T X i hG hi
  have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hG
  obtain ⟨U, hu, hl⟩ := X.exists_universal_of_finite_actions (T := T) (i := i) ht
    (fun v => X.isLinnell_of_isHughesFree (hi v)) (by
      intro M hm S hs j hj
      let _ : IsMulFG M := hm
      have hM := isLocallyIndicable_of_injective _ M.subtype_injective hG
      obtain ⟨V, hv, hh⟩ := h M K S (X.restrict M) j hs hM fun w =>
        (X.restrict M).isHughesFree_of_isLinnell
          (isLocallyIndicable_of_injective _ (stabilizer M w).subtype_injective hM) (hj w)
      exact ⟨V, hv, (X.restrict M).isLinnell_of_isHughesFree hh⟩)
  exact ⟨U, hu, X.isHughesFree_of_isLinnell ht hl⟩

theorem graphDescent_iff_finiteQuotient : GraphDescent.{u} ↔
    ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (N : Subgroup G) [N.Normal] [N.FiniteIndex] (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsTorsionFreeGroup G → IsLocallyIndicable N →
        (∀ v, X.IsLinnell _ (i v)) →
          ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i U) := by
  constructor
  · intro h G K _ _ _ T N _ _ X i _ hG hN hi
    obtain ⟨_, ⟨U, hu⟩, hf⟩ := h G K T N X i hG hN hi
    exact ⟨U, hu, (hf U hu).1⟩
  intro h G K _ _ T N _ _ X i hG hN hi
  obtain ⟨U, hu, hl⟩ := X.exists_universal_of_finite_actions (T := T) (i := i) hN hi (by
    intro M hm S hs j hj
    let _ : IsMulFG M := hm
    have hM : IsTorsionFreeGroup M := by
      intro g hg
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
      exact Subtype.ext (hG g (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, hn, by rw [← Subgroup.coe_pow, he, Subgroup.coe_one]⟩))
    exact h M K S (N.subgroupOf M) (X.restrict M) j hs hM
      (isLocallyIndicable_subgroupOf hN M) hj)
  refine ⟨X.hasUniqueLinnell_of_finiteIndex hN hl, ⟨U, hu⟩, fun V hv => ?_⟩
  obtain ⟨e, he, -⟩ := hu.existsUnique_ringEquiv hv
  have hh : X.IsLinnell ⊤ (X.treeRep T i V) :=
    X.isLinnell_of_ringEquiv hl e fun x => he (X.treeRingOf T i x)
  exact ⟨hh, X.section_basis hh⟩

end B0192
