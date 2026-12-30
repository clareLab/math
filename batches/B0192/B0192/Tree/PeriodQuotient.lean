module

public import B0192.Tree.TranslatedFiltration
public import B0192.Tree.StaggeredInduction
public import B0192.LocallyIndicable.OrderedQuotient

public section

namespace B0192.TreeAction.EdgeEmbedding

universe u

variable {P : Type u} [Group P] {T : TreeAction P} {e : T.EdgeEmbedding}
  {w : P} {S : Finset P}

theorem IsPeriod.deletion (h : e.IsPeriod w S) (hs : S.Nonempty)
    (hl : IsLocallyIndicable P) (hp : ∀ b : P, ∀ k : ℕ, 2 ≤ k → w ≠ b ^ k) :
    IsLocallyIndicable (P ⧸ Subgroup.normalClosure {w}) ∧
      ∀ g ∈ Subgroup.normalClosure {w}, (∃ v, e.complement.Reachable v (g • v)) → g = 1 := by
  let N := Subgroup.normalClosure {w}
  have hh := ordered_quotient_criterion (QuotientGroup.mk' N) QuotientGroup.mk_surjective
    w (QuotientGroup.ker_mk' N) (fun g => ∃ v, e.complement.Reachable v (g • v)) S hs
  rw [QuotientGroup.ker_mk'] at hh
  apply hh.mpr
  intro H A d hf ha hd hc
  let _ : IsMulFG H := hf
  obtain ⟨R, D, n, hr, hd', hm, he⟩ := h.staggered hs hp hd ha
  have hu : relatorsBefore R n ⊆ N.comap H.subtype := by
    intro k hk
    obtain ⟨a, ha⟩ := isConj_iff.mp (he k hk)
    change k.val ∈ N
    rw [← ha]
    exact Subgroup.Normal.conj_mem w (Subgroup.subset_normalClosure (Set.mem_singleton w)) a
  have ht : DetectsCharacters (relatorsBefore R n) := by
    apply hc.mono
    rintro k ⟨a, ha, hk⟩
    exact hm a ha k hk
  obtain ⟨htop, hv⟩ := hr.generation
    (isLocallyIndicable_of_injective H.subtype H.subtype_injective hl) ht _ hu
  constructor
  · intro g hg
    have hh' : (⟨g, hg⟩ : H) ∈ N.comap H.subtype := by rw [htop]; exact Subgroup.mem_top _
    exact hh'
  rintro g hg ⟨v, hgv⟩
  exact congrArg Subtype.val (hv v ⟨g, hg⟩ (hgv.mono hd'))

theorem IsPeriod.quotient (h : e.IsPeriod w S) (hs : S.Nonempty)
    (hl : IsLocallyIndicable P) (hp : ∀ b : P, ∀ k : ℕ, 2 ≤ k → w ≠ b ^ k) :
    IsLocallyIndicable (P ⧸ Subgroup.normalClosure {w}) ∧
      ∀ g ∈ Subgroup.normalClosure {w}, (∃ v : T.V, g • v = v) → g = 1 := by
  obtain ⟨hg, hk⟩ := h.deletion hs hl hp
  refine ⟨hg, fun g h' => ?_⟩
  rintro ⟨v, hv⟩
  exact hk g h' ⟨v, by rw [hv]⟩


end B0192.TreeAction.EdgeEmbedding
