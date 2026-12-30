module

public import B0192.Descent.Restriction
public import B0192.CrossedProduct.LinnellHughesFree
public import B0192.GraphRing.UniversalProperty
public import B0192.Reduction

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  (N : Subgroup G)

def restrictSub (H : Subgroup N) : (X.restrict N).sub H →+* X.sub (H.map N.subtype) :=
  ((X.sub N).subtype.comp ((X.restrict N).sub H).subtype).codRestrict _
    fun x => (X.mem_restrict_sub_iff N H x.val).1 x.2

theorem restrictSub_bijective (H : Subgroup N) : Function.Bijective (X.restrictSub N H) := by
  constructor
  · intro a b hab
    have hh := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext hh)
  · intro y
    have h : H.map N.subtype ≤ N := by rintro _ ⟨a, _, rfl⟩; exact a.2
    let x : X.sub N := ⟨y, X.sub_mono h y.2⟩
    exact ⟨⟨x, (X.mem_restrict_sub_iff N H x).2 y.2⟩, rfl⟩

theorem isHughesFree_restrictSub (H : Subgroup N) {j : DivRep (X.sub (H.map N.subtype))}
    (hj : X.IsHughesFree _ j) :
    (X.restrict N).IsHughesFree H (j.comp (X.restrictSub N H)) := by
  let e := H.equivMapOfInjective N.subtype N.subtype_injective
  refine isHughesFree_transfer X (X.restrict N) e _ (X.restrictSub_bijective N H)
    (fun g => rfl) ?_ hj
  intro M P hM hP hc x
  have he : M.map N.subtype = P := by
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hc ⟨a, hM ha⟩).1 ha
    · intro hg
      obtain ⟨a, ha, rfl⟩ := hP hg
      exact ⟨a, (hc ⟨a, ha⟩).2 hg, rfl⟩
  rw [← he]
  exact X.mem_restrict_sub_iff N M x.val

variable (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))

theorem map_stabilizer_le (v : T.V) :
    (stabilizer N v).map N.subtype ≤ stabilizer G v := by
  rintro _ ⟨a, ha, rfl⟩
  exact ha

def restrictVertex (v : (T.restrict N).V) :
    DivRep ((X.restrict N).sub (stabilizer N v)) :=
  (X.coefficientRep (i v) (map_stabilizer_le N T v)).comp (X.restrictSub N (stabilizer N v))

theorem isHughesFree_restrictVertex (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (v : (T.restrict N).V) :
    (X.restrict N).IsHughesFree _ (X.restrictVertex N T i v) := by
  apply X.isHughesFree_restrictSub
  refine X.isHughesFree_of_isLinnell (isLocallyIndicable_of_le ?_ hN)
    (X.isLinnell_coefficientRep _ (hi v))
  rintro _ ⟨a, _, rfl⟩
  exact a.2

theorem existsUnique_restrictTreeRingHom :
    ∃! q : (X.restrict N).treeRing (T.restrict N) (X.restrictVertex N T i) →+*
      X.treeRing T i, ∀ x : X.sub N,
      q ((X.restrict N).treeRingOf (T.restrict N) (X.restrictVertex N T i) x) =
        X.treeRingOf T i x := by
  let p : ∀ v : (T.restrict N).V, (X.restrictVertex N T i v).D →+* X.treeRing T i :=
    fun v => (X.vertexMap T i v).comp
      (X.coefficientField (i v) ((stabilizer N v).map N.subtype)).subtype
  refine (X.restrict N).existsUnique_treeRingHom
    ((X.treeRingOf T i).comp (X.sub N).subtype) p ?_ ?_
  · intro v x
    exact X.vertexMap_apply T i v (Subring.inclusion (X.sub_mono (map_stabilizer_le N T v))
      (X.restrictSub N (stabilizer N v) x))
  · intro v
    let j := X.coefficientRep (i v) (map_stabilizer_le N T v)
    change Subfield.closure (Set.range (j.map.comp (X.restrictSub N (stabilizer N v)))) = ⊤
    erw [RingHom.coe_comp, (X.restrictSub_bijective N (stabilizer N v)).2.range_comp]
    exact X.isEpic_coefficientRep (i v) (map_stabilizer_le N T v)

end B0192.CrossedProduct
