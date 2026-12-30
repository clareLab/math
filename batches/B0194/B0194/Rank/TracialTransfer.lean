module

public import B0194.Rank.TracialLimit

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

universe u

variable {G H : Type u} [Group G] [Group H] {I : Type*} {q : F →* G}
  {Y : I → TracialRepresentation F} {l : Filter I}

theorem restrict_rank {L : Type*} [Group L] (i : L →* F)
    (A : Mat (MonoidAlgebra ℂ L) m n) :
    (X.restrict i).rank A = X.rank (A.map (mapDomain i)) := by
  have he (a : MonoidAlgebra ℂ L) :
      lift ℂ _ L (X.restrict i).π a = lift ℂ _ F X.π (mapDomain i a) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero]; rfl
    | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]; rfl
    | single g c => rw [mapDomain_single, lift_single, lift_single]; rfl
  have hm : (X.restrict i).operator A = X.operator (A.map (mapDomain i)) := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
    exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun k _ =>
      congrArg (fun t : X.E →L[ℂ] X.E => t (x k)) (he (A j k))
  exact congrArg (fun T : X.Space n →L[ℂ] X.Space m => dim T.range) hm

theorem Converges.restrict {L : Type*} [Group L] (h : Converges q Y l) (i : L →* F) :
    Converges (q.comp i) (fun j => (Y j).restrict i) l := by
  intro m n A
  simp only [restrict_rank, ← mapDomain_comp_matrix]
  exact h _ _ _

theorem Approximates.relative (h : Approximates q Y l) (hh : ClassB H) (f : G →* H) :
    Converges q Y l ↔ Converges (q.comp (f.ker.comap q).subtype)
      (fun j => (Y j).restrict (f.ker.comap q).subtype) l := by
  refine ⟨fun hc => hc.restrict _, fun hc m n A => ?_⟩
  let g := f.comp q.range.subtype
  have ht := hh.transfersOver _ _ _ (RelativeExtension.ker g)
  rw [← vnRank_rangeRestrict, Filter.tendsto_iff_ultrafilter]
  intro ω hw
  obtain ⟨r, hd, hr⟩ := h.rangeRestrict.limit_rank q.rangeRestrict_surjective hw
  suffices AgreesOnSubgroup r g.ker by
    rw [← ht.rank_eq r hd this]
    exact hr m n A
  intro a b B
  let i := comapInclusion q.rangeRestrict g.ker
  obtain ⟨D, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ i)
    (mapDomainRingHom_surjective (comapInclusion_surjective q.rangeRestrict_surjective g.ker)) B
  have hd' (Z : Mat (MonoidAlgebra ℂ (f.ker.comap q)) a b) :
      Tendsto (fun j => (Y j).rank (Z.map (mapDomain (f.ker.comap q).subtype))) ω
        (𝓝 (vnRank (Z.map (mapDomain (q.rangeRestrict.comp (f.ker.comap q).subtype))))) := by
    have hc' := (hc a b Z).mono_left hw
    simp only [restrict_rank] at hc'
    rw [mapDomain_comp_subtype, vnRank_rangeRestrict, ← mapDomain_comp_subtype]
    exact hc'
  have he := hr a b (D.map (mapDomain (g.ker.comap q.rangeRestrict).subtype))
  change r.rank ((D.map (mapDomain i)).map (mapDomain g.ker.subtype)) = vnRank _
  rw [← vnRank_map_hom g.ker.subtype_injective (D.map _)]
  change _ = vnRank ((D.map (mapDomain i)).map (mapDomain g.ker.subtype))
  rw [mapDomain_comp_matrix]
  rw [mapDomain_comp_matrix] at he
  exact tendsto_nhds_unique he (hd' D)

end B0194.TracialRepresentation
