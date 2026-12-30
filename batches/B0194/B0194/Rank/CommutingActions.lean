module

public import B0194.Rank.GeneralApproximation
public import B0194.Rank.BisetCoordinates

@[expose] public noncomputable section

namespace B0194.CommutingActions

open Filter MonoidAlgebra

universe u v w

section

variable {F G I : Type*} [Group F] [Group G] {q : F →* G}
  {X : I → CommutingActions.{u} F} {l : Filter I}

def biset (Y : CommutingActions.{u} F) : Biset.{u} F :=
  Biset.ofEquiv Y.s Y.e Y.p Y.coordinates Y.commute

theorem Approximates.biset (h : Approximates q X l) :
    Biset.Approximates q (fun i => (X i).biset) l := by
  intro S ε hε
  filter_upwards [h S ε hε] with i hi
  obtain ⟨P, hp, hn⟩ := hi
  refine ⟨P, fun a ha g hg => ?_, hn⟩
  exact (Biset.ofEquiv_fixed _ _ _ (X i).coordinates (X i).commute g a).trans (hp a ha g hg)

theorem converges_iff : Converges q X l ↔ Biset.Converges q (fun i => (X i).biset) l := by
  unfold Converges Biset.Converges
  simp only [Biset.rank_eq]
  rfl

theorem Approximates.converges (h : Approximates q X l) (hg : ClassLPlus G) :
    Converges q X l := converges_iff.mpr (h.biset.converges_of_classLPlus hg)

theorem Approximates.restrict (h : Approximates q X l) {L : Type*} [Group L] (i : L →* F) :
    Approximates (q.comp i) (fun j => (X j).restrict i) l := by
  classical
  intro S ε hε
  filter_upwards [h (S.image i) ε hε] with j hj
  obtain ⟨P, hp, hn⟩ := hj
  exact ⟨P, fun a ha g hg => hp a ha (i g) (Finset.mem_image_of_mem i hg), hn⟩

theorem HasApproximation.converges (hg : HasApproximation.{u} G)
    {Y : ℕ → CommutingActions.{u} F} (h : Approximates q Y atTop) :
    Converges q Y atTop := by
  rw [converges_iff]
  intro m n A
  obtain ⟨r, i, B, rfl⟩ := exists_free_matrix A
  have hc := converges_iff.mp (hg r (q.comp i) _ (h.restrict i))
  have ht := hc m n B
  change Tendsto (fun j => ((Y j).biset.restrict i).rank.rank B) _ _ at ht
  simp only [Biset.restrict_rank, ← mapDomain_comp_matrix] at ht
  exact ht

end

variable {F I : Type*} [Group F] {X : I → CommutingActions.{u} F} {l : Filter I}
  {G H : Type w} [Group G] [Group H]

theorem relative_iff {q : F →* G} (h : Approximates q X l) (hh : ClassB H) (f : G →* H) :
    Converges q X l ↔ Converges (q.comp (f.ker.comap q).subtype)
      (fun j => (X j).restrict (f.ker.comap q).subtype) l := by
  rw [converges_iff, converges_iff]
  exact h.biset.converges_iff_of_classB hh f

theorem HasApproximation.extension (hh : ClassB H) (f : G →* H)
    (hk : HasApproximation.{u,w} f.ker) : HasApproximation.{u,w} G := by
  intro r q Y hy
  rw [relative_iff hy hh f]
  let i := comapInclusion q f.ker
  have ha : Approximates i (fun j => (Y j).restrict (f.ker.comap q).subtype) atTop := by
    intro S ε hε
    filter_upwards [hy.restrict (f.ker.comap q).subtype S ε hε] with j hj
    obtain ⟨P, hp, hn⟩ := hj
    refine ⟨P, fun a ha g hg => ?_, hn⟩
    exact (hp a ha g hg).trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  intro m n A
  have ht := hk.converges ha m n A
  rw [← vnRank_map_hom f.ker.subtype_injective (A.map (mapDomain i)), mapDomain_comp_matrix] at ht
  exact ht

end B0194.CommutingActions
