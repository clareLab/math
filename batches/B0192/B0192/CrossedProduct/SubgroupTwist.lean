module

public import B0192.CrossedProduct.LaurentPolynomial
public import B0192.CrossedProduct.RankTwist

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L : Subgroup G} (i : DivRep (X.sub L)) {H : Subgroup L} (α : H →* Multiplicative ℤ)

def subgroupTwist : X.sub (H.map L.subtype) →+* CentralLaurentSeries i.D :=
  (X.restrict (H.map L.subtype)).twist (X.subgroupMap i H)
    (α.comp (H.equivMapOfInjective L.subtype L.subtype_injective).symm.toMonoidHom)

theorem rightRank_le_subgroupTwist {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (X.sub (H.map L.subtype))) :
    rightRank (A.map (X.subgroupMap i H)) ≤ rightRank (A.map (X.subgroupTwist i α)) := by
  rw [rightRank_eq_columnRank, rightRank_eq_columnRank]
  exact (X.restrict (H.map L.subtype)).columnRank_le_twist (X.subgroupMap i H)
    (α.comp (H.equivMapOfInjective L.subtype L.subtype_injective).symm.toMonoidHom) A

theorem subgroupTwist_homogeneous (a : X.homogeneousUnits L) (ha : X.degree L a ∈ H)
    (x : X.sub (H.map L.subtype)) (hx : x.val = X.homogeneousValue a) :
    X.subgroupTwist i α x = SkewLaurentSeries.single (X.unitHom i a : i.D)
      (characterExponent α (X.degree L a)) := by
  let e := H.equivMapOfInjective L.subtype L.subtype_injective
  let y : H := ⟨X.degree L a, ha⟩
  let Y := X.restrict (H.map L.subtype)
  let c := (mem_homogeneousUnits.mp a.2).choose
  have he : x = Y.coeff c * (Y.unit (e y) : Y.R) :=
    Subtype.ext (hx.trans (X.homogeneousValue_eq a))
  have hf : X.subgroupMap i H x = X.unitHom i a :=
    congrArg i.map (Subtype.ext hx)
  change Y.twist (X.subgroupMap i H) (α.comp e.symm.toMonoidHom) x = _
  refine (congrArg (X.subgroupTwist i α) he).trans
    ((Y.twist_term (X.subgroupMap i H) (α.comp e.symm.toMonoidHom) (e y) c).trans ?_)
  refine congrArg₂ (fun d j => (SkewLaurentSeries.single d j : CentralLaurentSeries i.D))
    ((congrArg (X.subgroupMap i H) he.symm).trans hf) ?_
  change (α (e.symm (e y))).toAdd = _
  rw [e.symm_apply_apply, characterExponent_eq _ ha]

theorem rightRank_subgroupTwist_of_isHughesFree (hi : X.IsHughesFree L i)
    (ha : Function.Surjective α) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (X.sub (H.map L.subtype))) :
    rightRank (A.map (X.subgroupTwist i α)) = rightRank (A.map (X.subgroupMap i H)) := by
  obtain ⟨g, hg, he⟩ := X.exists_twist_of_isHughesFree i hi α ha
  have ht : X.subgroupTwist i α = g := by
    apply X.ringHom_ext_of_homogeneous
    intro u
    obtain ⟨c, x, hx, hu⟩ := mem_homogeneousUnits.mp u.2
    have hc : c ≠ 0 := fun h => X.val_ne_zero u.val (by rw [hu, h, map_zero, zero_mul])
    let a := X.termUnit L c hc (Subgroup.map_subtype_le H hx)
    have h : X.degree L a ∈ H := by
      obtain ⟨y, hy, hy'⟩ := hx
      have he : X.degree L a = y := Subtype.ext
        ((X.degree_termUnit L c hc _).trans hy'.symm)
      rw [he]
      exact hy
    rw [X.subgroupTwist_homogeneous i α a h _ hu]
    exact (hg a _ h (congrArg i.map (Subtype.ext hu))).symm
  rw [ht, he]

end B0192.CrossedProduct
