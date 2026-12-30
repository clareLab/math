module

public import B0194.Rank.BisetTransfer

@[expose] public noncomputable section

namespace B0194

open Filter MonoidAlgebra
open scoped Classical

universe u v w z

def GeneralApproximation (G : Type w) [Group G] : Prop :=
  ∀ (r : ℕ) (q : FreeGroup (Fin r) →* G) (X : ℕ → Biset.{u} (FreeGroup (Fin r))),
    Biset.Approximates q X atTop → Biset.Converges q X atTop

variable {F : Type v} {G H : Type w} {L : Type z} [Group F] [Group G] [Group H] [Group L]

theorem exists_free_matrix {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    ∃ (r : ℕ) (i : FreeGroup (Fin r) →* F) (B : Mat (MonoidAlgebra ℂ (FreeGroup (Fin r))) m n),
      B.map (mapDomain i) = A := by
  let P (K : Subgroup F) := ∃ (r : ℕ) (i : FreeGroup (Fin r) →* F), i.range = K
  have hp (S : Finset F) : ∃ K : Subgroup F, (∀ g ∈ S, g ∈ K) ∧ P K := by
    let e := Fintype.equivFin S
    let i := FreeGroup.lift fun j => (e.symm j).val
    refine ⟨i.range, fun g hg => ⟨FreeGroup.of (e ⟨g, hg⟩), ?_⟩, _, i, rfl⟩
    simp [i]
  obtain ⟨_, ⟨r, i, rfl⟩, B, rfl⟩ := exists_subgroup_matrix P hp A
  obtain ⟨C, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ i.rangeRestrict)
    (mapDomainRingHom_surjective i.rangeRestrict_surjective) B
  exact ⟨r, i, C, Matrix.ext fun a b => (rangeRestrict_mapDomain i (C a b)).symm⟩

theorem GeneralApproximation.converges (hg : GeneralApproximation.{u,w} G)
    {q : F →* G} {X : ℕ → Biset.{u} F} (h : Biset.Approximates q X atTop) :
    Biset.Converges q X atTop := by
  intro m n A
  obtain ⟨r, i, B, rfl⟩ := exists_free_matrix A
  have ht := hg r (q.comp i) _ (h.restrict i) m n B
  simp only [Biset.restrict_rank, ← mapDomain_comp_matrix] at ht
  exact ht

theorem GeneralApproximation.of_injective {i : L →* G} (hi : Function.Injective i)
    (hg : GeneralApproximation.{u,w} G) : GeneralApproximation.{u,z} L := by
  intro r q X h m n A
  have he : Biset.Approximates (i.comp q) X atTop := by
    intro S ε hε
    filter_upwards [h S ε hε] with j hj
    obtain ⟨P, hp, hn⟩ := hj
    refine ⟨P, fun a ha g hg => ?_, hn⟩
    rw [hp a ha g hg, MonoidHom.comp_apply, ← map_one i, hi.eq_iff]
  have ht := hg r _ X he m n A
  rwa [← mapDomain_comp_matrix, vnRank_map_hom hi] at ht

theorem ClassLPlus.generalApproximation (h : ClassLPlus G) : GeneralApproximation.{u,w} G :=
  fun _ _ _ hx => hx.converges_of_classLPlus h

theorem ClassB.generalApproximation (h : ClassB H) (f : G →* H)
    (hk : GeneralApproximation.{u,w} f.ker) : GeneralApproximation.{u,w} G := by
  intro r q X hx
  rw [hx.converges_iff_of_classB h f]
  let i := comapInclusion q f.ker
  have ha : Biset.Approximates i (fun j => (X j).restrict (f.ker.comap q).subtype) atTop := by
    intro S ε hε
    filter_upwards [hx.restrict (f.ker.comap q).subtype S ε hε] with j hj
    obtain ⟨P, hp, hn⟩ := hj
    refine ⟨P, fun a ha g hg => ?_, hn⟩
    exact (hp a ha g hg).trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  intro m n A
  have ht := hk.converges ha m n A
  rw [← vnRank_map_hom f.ker.subtype_injective (A.map (mapDomain i)), mapDomain_comp_matrix] at ht
  exact ht

end B0194
