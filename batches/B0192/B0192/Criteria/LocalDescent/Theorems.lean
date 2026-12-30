module

public import B0192.Criteria.LocalDescent.FiniteIndex

public section

namespace B0192

universe u

open Filter MulAction

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem graphDescent_of_unique_restrictions
    (hi : ∀ v, (i v).IsEpic)
    (h : ∀ M : Subgroup G, M.FG →
      (X.restrict M).HasUniqueLinnell ∧ IsSylvesterDomain (X.restrictedTreeRing T i M) ∧
        ∃ V : DivRep (X.restrictedTreeRing T i M), V.IsUniversal ∧
          X.IsLinnell M (V.comp (X.restrictedTreeMap T i M))) :
    IsSylvesterDomain (X.treeRing T i) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsLinnell ⊤ (X.treeRep T i U) := by
  classical
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  have hf (s : Finset G) : (H s).FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩
  have hh (g : G) : ∀ᶠ s in atTop, g ∈ H s := eventually_mem_closure_finset g
  have hr := X.isSylvesterDomain_treeRing_of_eventually H hh T i hi
    (Eventually.of_forall fun s => (h (H s) (hf s)).2.1)
  refine ⟨hr, fun U hu => X.isLinnell_of_fg_coefficientRep (X.isEpic_treeRep T i hi hu.2.1) ?_⟩
  intro M hm hfg
  obtain ⟨B, hb, hB⟩ := (h M hfg).1
  refine X.isLinnell_coefficientRep_of_rank (X.isLinnell_of_restrict M hb) hm ?_
  intro n A
  have hl := eventually_le_of_fg H hh hfg
  have heq := X.eventually_innerRank_restrictedTreeMap H hh T i hi A
  obtain ⟨s, hs, he⟩ := (hl.and heq).exists
  obtain ⟨hr', V, hv, hl'⟩ := (h (H s) (hf s)).2
  have ha := hv.columnRank_rectangular hr'
    (A.map ((X.restrictedTreeMap T i (H s)).comp (Subring.inclusion (X.sub_mono hs))))
  have hb' := hu.columnRank_rectangular hr (A.map ((X.treeRingOf T i).comp (X.sub M).subtype))
  exact (X.columnRank_of_unique_restriction hs hl' hB A).trans
    (ha.trans ((he hs).trans hb'.symm))

end CrossedProduct

theorem localGraphDescent : LocalGraphDescent.{u} := by
  intro G K _ _ T X hg
  constructor
  · constructor
    · rintro ⟨D, hd, -⟩ v
      exact ⟨_, X.isLinnell_coefficientRep (show stabilizer G v ≤ ⊤ from le_top) hd⟩
    intro hv
    choose i hi using hv
    exact X.hasUniqueLinnell_of_fg fun M hm =>
      (CrossedProduct.exists_universal_linnell_restriction (T := T) (i := i) hg hi M hm).1
  intro i hi
  obtain ⟨hr, hl⟩ := CrossedProduct.graphDescent_of_unique_restrictions
    (T := T) (i := i) (fun v => (hi v).2.1)
    (CrossedProduct.exists_universal_linnell_restriction (T := T) (i := i) hg hi)
  obtain ⟨V, hv, -⟩ := sylvesterUniversal _ hr
  refine ⟨hr, ⟨V, hv⟩, fun U hu => ⟨hl U hu, fun m n A =>
    ⟨hu.rightRank_eq_innerRank hr A, fun B _ d ρ => ?_⟩⟩⟩
  exact sylvesterMatrixRank _ hr U hu B d ρ m n A


end B0192
