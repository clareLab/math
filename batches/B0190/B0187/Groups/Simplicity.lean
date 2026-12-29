module

public import B0187.Groups.Localization
public import B0187.Groups.FreeAlgebra

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {A : Type*} [Ring A] [IsSimpleRing A] {r : RankFunction A}

theorem isSimpleGroup_projectiveEnvelope (β : ℕ → A) (hβ : Function.Surjective β)
    (hr : IsSylvesterRank r) (hf : r.IsFaithful) (hv : IsVonNeumannRegular A) :
    IsSimpleGroup (ProjectiveElementaryGroup (envelopeSubring β)) := by
  let D := envelopeSubring β
  let P := ProjectiveElementaryGroup D
  have : Infinite D := infinite_envelopeSubring β
  have : Infinite P := infinite_projectiveElementaryGroup
  have hs : Function.Surjective (projectiveMap D) := QuotientGroup.mk'_surjective _
  refine { eq_bot_or_eq_top_of_normal := fun H _ => ?_ }
  by_cases h : H = ⊥
  · exact Or.inl h
  right
  have he : ¬ ∀ x ∈ H, x = 1 := fun hh =>
    h (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hh x hx))
  push Not at he
  obtain ⟨x, hx, hne⟩ := he
  obtain ⟨g, rfl⟩ := hs x
  let φ := (QuotientGroup.mk' H).comp (projectiveMap D)
  have hg : φ g = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have hnc : g ∉ Subgroup.center (ElementaryGroup 5 D) :=
    fun hc => hne ((QuotientGroup.eq_one_iff _).mpr hc)
  refine top_unique fun y _ => ?_
  obtain ⟨u, rfl⟩ := hs y
  exact (QuotientGroup.eq_one_iff _).mp (trivial_of_noncentral β hβ hr hf hv φ g hg hnc u)

end

end B0187
