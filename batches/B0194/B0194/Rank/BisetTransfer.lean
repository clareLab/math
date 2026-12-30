module

public import B0194.Rank.BisetLimit

@[expose] public noncomputable section

namespace B0194.Biset

open Filter Topology MonoidAlgebra

universe u v w z

variable {F : Type v} {G H : Type w} {L I : Type*} [Group F] [Group G] [Group H] [Group L]
  {q : F →* G} {X : I → Biset.{u} F} {l : Filter I}

def restrict (Y : Biset.{u} F) (i : L →* F) : Biset.{u} L where
  H := Y.H
  n := Y.n
  action := Y.action.comp i
  commute g := Y.commute (i g)

theorem restrict_block (Y : Biset.{u} F) (i : L →* F) (x : MonoidAlgebra ℂ L) :
    (Y.restrict i).block x = Y.block (mapDomain i x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [mapDomain_zero]
    exact (map_zero (Y.restrict i).representation).trans (map_zero Y.representation).symm
  | add x y hx hy =>
    rw [mapDomain_add, block_add, block_add, hx, hy]
    rfl
  | single g c =>
    rw [mapDomain_single]
    refine Matrix.ext fun a b => ?_
    exact ((Y.restrict i).block_single g c a b).trans (Y.block_single (i g) c a b).symm

theorem restrict_rank (Y : Biset.{u} F) (i : L →* F) {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ L) m n) :
    (Y.restrict i).rank.rank A = Y.rank.rank (A.map (mapDomain i)) := by
  have he : (Y.restrict i).matrix A = Y.matrix (A.map (mapDomain i)) := by
    refine Matrix.ext fun a b => ?_
    exact congrArg (fun M => M a.2 b.2) (Y.restrict_block i (A a.1 b.1))
  rw [rank_eq, rank_eq, he]
  rfl

theorem Approximates.restrict (h : Approximates q X l) (i : L →* F) :
    Approximates (q.comp i) (fun j => (X j).restrict i) l := by
  classical
  intro S ε hε
  filter_upwards [h (S.image i) ε hε] with j hj
  obtain ⟨P, hp, he⟩ := hj
  exact ⟨P, fun a ha g hg => hp a ha (i g) (Finset.mem_image_of_mem i hg), he⟩

theorem Converges.restrict (h : Converges q X l) (i : L →* F) :
    Converges (q.comp i) (fun j => (X j).restrict i) l := by
  intro m n A
  simp only [restrict_rank, ← mapDomain_comp_matrix]
  exact h _ _ _

theorem agreesOnSubgroup {ω : Ultrafilter I} (hq : Function.Surjective q)
    (hω : (ω : Filter I) ≤ l) (r : SylvesterRank (MonoidAlgebra ℂ G))
    (hr : ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
      Tendsto (fun j => (X j).rank.rank A) ω (𝓝 (r.rank (A.map (mapDomain q)))))
    (K : Subgroup G)
    (hc : Converges (q.comp (K.comap q).subtype)
      (fun j => (X j).restrict (K.comap q).subtype) l) : AgreesOnSubgroup r K := by
  intro m n A
  let i := comapInclusion q K
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ i)
    (mapDomainRingHom_surjective (comapInclusion_surjective hq K)) A
  have ht := (hc m n B).mono_left hω
  simp only [restrict_rank] at ht
  have he := hr m n (B.map (mapDomain (K.comap q).subtype))
  rw [mapDomain_comp_matrix] at he
  change r.rank ((B.map (mapDomain i)).map (mapDomain K.subtype)) = vnRank _
  rw [mapDomain_comp_matrix, ← vnRank_map_hom K.subtype_injective (B.map _)]
  change _ = vnRank ((B.map (mapDomain i)).map (mapDomain K.subtype))
  rw [mapDomain_comp_matrix]
  exact tendsto_nhds_unique he ht

theorem Approximates.converges_iff (h : Approximates q X l) (hq : Function.Surjective q)
    {K : Subgroup G} (ht : RankTransfer K) :
    Converges q X l ↔ Converges (q.comp (K.comap q).subtype)
      (fun j => (X j).restrict (K.comap q).subtype) l := by
  refine ⟨fun hc => hc.restrict _, fun hc m n A => ?_⟩
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  obtain ⟨r, hd, hr⟩ := (h.mono hω).exists_rank hq
  have ha := agreesOnSubgroup hq hω r hr K hc
  rw [← ht.rank_eq r hd ha]
  exact hr m n A

theorem Approximates.converges_iff_of_classB (h : Approximates q X l) (hh : ClassB H)
    (f : G →* H) :
    Converges q X l ↔ Converges (q.comp (f.ker.comap q).subtype)
      (fun j => (X j).restrict (f.ker.comap q).subtype) l := by
  refine ⟨fun hc => hc.restrict _, fun hc m n A => ?_⟩
  let g := f.comp q.range.subtype
  have ht := hh.transfersOver _ _ _ (RelativeExtension.ker g)
  have he : Converges q.rangeRestrict X l := by
    apply (h.rangeRestrict.converges_iff q.rangeRestrict_surjective ht).mpr
    intro m n B
    rw [mapDomain_comp_subtype, vnRank_rangeRestrict, ← mapDomain_comp_subtype]
    exact hc m n B
  rw [← vnRank_rangeRestrict]
  exact he m n A

end B0194.Biset
