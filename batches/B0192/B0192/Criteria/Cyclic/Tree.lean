module

public import B0192.Criteria.Cyclic.Theorems

public section

namespace B0192

open MulAction

universe u

variable {G Q K : Type u} [Group G] [Group Q] [DivisionRing K]

theorem IsVirtuallyLocallyIndicable.of_ker (p : G →* Q) (h : IsLocallyIndicable p.ker)
    (hv : IsVirtuallyLocallyIndicable Q) : IsVirtuallyLocallyIndicable G := by
  obtain ⟨N, hn, hf, hl⟩ := hv
  let L := N.comap p
  let f := (p.comp L.subtype).codRestrict N (fun x => x.2)
  let i := (L.subtype.comp f.ker.subtype).codRestrict p.ker fun x =>
    congrArg (fun y : N => y.val) (show f x.val = 1 from x.2)
  have hi : Function.Injective i := fun x y h' => Subtype.ext (Subtype.ext
    (congrArg (fun z : p.ker => z.val) h'))
  exact ⟨L, inferInstance, inferInstance, isLocallyIndicable_of_ker f
    (isLocallyIndicable_of_injective i hi h) hl⟩

theorem virtuallyLocallyIndicable_of_cyclic (G : Type u) [Group G] [IsCyclic G] :
    IsVirtuallyLocallyIndicable G := by
  cases finite_or_infinite G with
  | inl h => exact ⟨⊥, inferInstance, inferInstance, isLocallyIndicable_of_subsingleton _⟩
  | inr h =>
    let e : G ≃* Multiplicative ℤ := intCyclicMulEquiv.symm
    let f := e.toMonoidHom
    have hh (x : f.ker) : x = 1 := Subtype.ext
      (e.injective ((show e x.val = 1 from x.2).trans (map_one e).symm))
    have : Subsingleton f.ker := ⟨fun x y => (hh x).trans (hh y).symm⟩
    have hl := isHughesFreeEmbeddable_of_character f
      (isLewin_of_subsingleton f.ker).isHughesFreeEmbeddable
    exact ⟨⊤, inferInstance, inferInstance,
      isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hl.1⟩

theorem TreeAction.FreeOnEdges.virtualIndicability_and_linnell [IsMulFG G]
    (ht : IsTorsionFreeGroup G) (p : G →* Q) (hk : IsLocallyIndicable p.ker)
    {T : TreeAction Q} (he : T.FreeOnEdges)
    (hv : ∀ v : T.V, IsVirtuallyLocallyIndicable (stabilizer Q v))
    (hl : ∀ v : (T.compHom p).V, HasLinnellDivisionRings K (stabilizer G v)) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  let _ : IsMulFG p.range := IsMulFG.of_surjective p.rangeRestrict p.rangeRestrict_surjective
  have hh : IsVirtuallyLocallyIndicable p.range := by
    apply (he.comp p.range.subtype p.range.subtype_injective).virtuallyLocallyIndicable_of_fg
    intro v
    exact (hv v).of_injective (stabilizerInclusion T p.range v)
      (stabilizerInclusion_injective T p.range v)
  have hu : IsVirtuallyLocallyIndicable G := by
    apply IsVirtuallyLocallyIndicable.of_ker p.rangeRestrict _ hh
    have h : p.rangeRestrict.ker = p.ker := by
      ext x
      exact ⟨fun h => congrArg (fun y : p.range => y.val)
        (show p.rangeRestrict x = 1 from h), fun h => Subtype.ext h⟩
    rwa [h]
  refine ⟨hu, fun X => ?_⟩
  obtain ⟨N, hn, hf, hi⟩ := hu
  have hex (v : (T.compHom p).V) : ∃ j : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ j := by
    obtain ⟨j, hj, _⟩ := hl v (X.restrict _)
    exact ⟨_, X.isLinnell_of_restrict _ hj⟩
  choose j hj using hex
  exact (graphDescent G K (T.compHom p) N X j ht hi hj).1

theorem virtualIndicability_and_linnell_of_cyclic_stabilizers [IsMulFG G]
    (ht : IsTorsionFreeGroup G) (p : G →* Q) (hc : ∀ a b : p.ker, a * b = b * a)
    (T : TreeAction Q) (he : T.FreeOnEdges) (hv : ∀ v : T.V, IsCyclic (stabilizer Q v)) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  have ha := isHereditarilyHughesFreeEmbeddable_of_commutative
    (isTorsionFreeGroup_subgroup ht p.ker) hc
  have hk := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)).1
  refine he.virtualIndicability_and_linnell ht p hk
    (fun v => @virtuallyLocallyIndicable_of_cyclic _ _ (hv v)) ?_
  intro v
  let H := stabilizer G v
  let N := stabilizer Q (show T.V from v)
  let f := (p.comp H.subtype).codRestrict N fun x => x.2
  have h : IsCyclic N := hv v
  have hh (a b : f.ker) : a * b = b * a := by
    let i (x : f.ker) : p.ker := ⟨x.val.val,
      congrArg (fun y : N => y.val) (show f x.val = 1 from x.2)⟩
    exact Subtype.ext (Subtype.ext (congrArg (fun z : p.ker => z.val) (hc (i a) (i b))))
  have hu := (abelianByCyclicDivision H N (isTorsionFreeGroup_subgroup ht H) f hh).1
  exact (virtualIndicability_and_linnell_of_hughesFree K
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hu ⊤))).2


end B0192
