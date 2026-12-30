module

public import B0192.GraphRing.FinitelyGenerated
public import B0192.GraphRing.FixedPoint
public import B0192.Sylvester.RowPartition

@[expose] public section

namespace B0192

universe u

open MulAction Matrix

theorem isSylvesterDomain_of_equiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (hs : IsSylvesterDomain S) : IsSylvesterDomain R := by
  let := hs.1
  refine ⟨e.symm.injective.nontrivial, fun m n r A B h => ?_⟩
  have he {a b : ℕ} (C : Matrix (Fin a) (Fin b) R) :
      innerRank C ≤ innerRank (C.map e.toRingHom) := by
    have hh := innerRank_map_le e.symm.toRingHom (C.map e.toRingHom)
    have hc : (C.map e.toRingHom).map e.symm.toRingHom = C := by
      ext i j
      exact e.symm_apply_apply _
    rwa [hc] at hh
  exact (add_le_add (he A) (he B)).trans (hs.2 m n r _ _ (by
    rw [← Matrix.map_mul, h, Matrix.map_zero _ (map_zero _)]))

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T : TreeAction G} {N : Subgroup G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem isSylvesterDomain_of_stabilizer_eq_top [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) {v : T.V} (hv : stabilizer G v = ⊤) :
    IsSylvesterDomain (X.treeRing T i) := by
  have hj : ∃ j : DivRep (X.sub ⊤), X.IsLinnell ⊤ j := by rw [← hv]; exact ⟨_, hi v⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨e, _⟩ := X.exists_equiv_of_stabilizer_eq_top (T := T) (i := i) hN hi hv hj
  exact isSylvesterDomain_of_equiv e (isSylvesterDomain_divisionRing j.D)

theorem graphDescent_of_locallyElliptic [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v))
    (hf : ∀ M : Subgroup G, M.FG → ∃ v : T.V, M ≤ stabilizer G v) :
    IsSylvesterDomain (X.treeRing T i) ∧ X.HasUniqueLinnell ∧
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsLinnell ⊤ (X.treeRep T i U) := by
  refine X.graphDescent_of_fg (T := T) (i := i) hN (fun v => (hi v).2.1) ?_
  intro M hm
  obtain ⟨v, hv⟩ := hf M hm
  let w : (T.restrict M).V := v
  have hw : stabilizer M w = ⊤ := eq_top_iff.mpr fun g _ => hv g.2
  have hl := X.isLinnell_restrictVertex M T i hi
  have hu := isLocallyIndicable_subgroupOf hN M
  have hr := (X.restrict M).isSylvesterDomain_of_stabilizer_eq_top
    (T := T.restrict M) (i := X.restrictVertex M T i) hu hl hw
  obtain ⟨_, ⟨U, hU⟩, h⟩ := (X.restrict M).graphDescent_of_stabilizer_eq_top
    (T := T.restrict M) (i := X.restrictVertex M T i) hu hl hw
  exact ⟨hr, U, hU, h U hU⟩

theorem graphCombination_of_locallyElliptic (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v))
    (hf : ∀ M : Subgroup G, M.FG → ∃ v : T.V, M ≤ stabilizer G v) :
    IsSylvesterDomain (X.treeRing T i) ∧
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hG
  obtain ⟨hr, _, hu, h⟩ := X.graphDescent_of_locallyElliptic (T := T) (i := i) ht
    (fun v => X.isLinnell_of_isHughesFree (hi v)) hf
  exact ⟨hr, hu, fun U hU => X.isHughesFree_of_isLinnell ht (h U hU)⟩

end CrossedProduct

end B0192
