module

public import B0194.Rank.RelativeTree
public import B0194.Rank.FiniteCenter

@[expose] public noncomputable section

namespace B0194

open Filter MonoidAlgebra

universe u

variable {G H : Type u} [Group G] [Group H] {K : Subgroup G}

def complexGroupAlgebraEquiv (G : Type*) [Group G] :
    MonoidAlgebra (⊤ : Subfield ℂ) G ≃+* MonoidAlgebra ℂ G :=
  RingEquiv.ofBijective (toComplexHom ⊤ G) ⟨by
    intro x y he
    ext g
    rw [← coeff_toComplex, ← coeff_toComplex]
    exact congrArg (fun z : MonoidAlgebra ℂ G => z.coeff g) he,
    toComplexHom_surjective G⟩

theorem RankTransfer.relativelyMaximal (h : RankTransfer K) : RelativelyMaximal ⊤ G K := by
  intro p hd ha m n A
  let e := complexGroupAlgebraEquiv G
  let r := p.comap e.symm.toRingHom
  have he {a b : ℕ} (X : Mat (MonoidAlgebra (⊤ : Subfield ℂ) G) a b) :
      r.rank (X.map (toComplexHom ⊤ G)) = p.rank X := by
    change p.rank ((X.map e).map e.symm) = _
    exact congrArg p.rank (Matrix.ext fun i j => e.symm_apply_apply _)
  rw [← he, tau_eq]
  refine h.rank_eq r ?_ ?_ _ _ _
  · intro a b B
    obtain ⟨X, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) B
    rw [he]
    exact hd _ _ _
  intro a b B
  obtain ⟨X, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective K) B
  let Y := X.map (mapDomain K.subtype)
  have hy : (X.map (toComplexHom ⊤ K)).map (mapDomain K.subtype) =
      Y.map (toComplexHom ⊤ G) := Matrix.ext fun i j => (toComplex_mapDomain ⊤ (X i j)).symm
  rw [← vnRank_map_hom K.subtype_injective (X.map _), hy, he]
  exact ha _ _ _

variable {F I : Type*} [Group F] {Q : I → Type*} [∀ j, Group (Q j)] {l : Filter I}
  {q : F →* G} {p : ∀ j, F →* Q j}

theorem RankTransfer.rankConvergence_iff (ht : RankTransfer K)
    (h : MarkedConvergence q p l) (hq : Function.Surjective q) :
    ConvergesInRank q p l ↔ ConvergesInRank (q.comp (K.comap q).subtype)
      (fun j => (p j).comp (K.comap q).subtype) l := by
  refine ⟨fun hc => hc.subgroup _, fun hc m n A => ?_⟩
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have h' : MarkedConvergence q p (ω : Filter I) := fun g => (h g).filter_mono hω
  obtain ⟨r, hd, hr⟩ := h'.exists_rank hq
  have ha := agreesOnSubgroup_of_rankConvergence hq hω r hr K hc
  rw [← ht.rank_eq r hd ha]
  exact hr m n A

theorem ConvergesInRank.comp_injective {L : Type*} [Group L]
    (h : ConvergesInRank q p l) {i : G →* L} (hi : Function.Injective i) :
    ConvergesInRank (i.comp q) p l := by
  intro m n A
  rw [← mapDomain_comp_matrix, vnRank_map_hom hi]
  exact h m n A

theorem ClassB.rankConvergence_iff (h : ClassB H) (f : G →* H)
    (hc : MarkedConvergence q p l) :
    ConvergesInRank q p l ↔ ConvergesInRank (q.comp (f.ker.comap q).subtype)
      (fun j => (p j).comp (f.ker.comap q).subtype) l := by
  refine ⟨fun hh => hh.subgroup _, fun hh => ?_⟩
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro x
    filter_upwards [hc x] with j hj
    exact hj.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  let g := f.comp q.range.subtype
  have ht := h.transfersOver _ _ _ (RelativeExtension.ker g)
  have hp : ConvergesInRank q.rangeRestrict p l := by
    apply (ht.rankConvergence_iff he q.rangeRestrict_surjective).mpr
    intro m n A
    rw [mapDomain_comp_subtype, vnRank_rangeRestrict, ← mapDomain_comp_subtype]
    exact hh m n A
  intro m n A
  rw [← vnRank_rangeRestrict]
  exact hp m n A

end B0194
