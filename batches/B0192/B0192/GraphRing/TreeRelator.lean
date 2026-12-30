module

public import B0192.GraphRing.CharacterRelators
public import B0192.Tree.IncidenceAction

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

theorem relatorConclusion_of_bound (n : ℕ) (hl : IsLocallyIndicable P)
    (ht : T.FreeOnEdges) {w : P} (hp : ∀ a : P, ∀ k : ℕ, 2 ≤ k → w ≠ a ^ k)
    {o : T.V} (p : T.graph.Walk o (w • o)) (hs : (p.append (T.smulWalk w p)).IsPath)
    (he : ∃ x y, s(x, y) ∈ p.edges) (hn : (T.edgeTransporters p.edges).ncard ≤ n) :
    T.RelatorConclusion w := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    obtain ⟨x, y, he⟩ := he
    apply relatorConclusion_of_pathSubgroup p hl ht hp hs he
    let J := T.pathSubgroup w p.edges
    let r : J := ⟨w, T.mem_pathSubgroup w p.edges⟩
    let U := T.compHom J.subtype
    let _ : IsMulFG J := T.pathSubgroup_fg ht w p
    have hu := isLocallyIndicable_of_injective J.subtype J.subtype_injective hl
    have hf := ht.comp J.subtype J.subtype_injective
    have hr (a : J) (k : ℕ) (hk : 2 ≤ k) : r ≠ a ^ k :=
      fun h => hp a.val k hk (congrArg Subtype.val h)
    by_cases hd : DetectsCharacters {r}
    · have htop := zpowers_eq_top_of_detects (T := U) hu hf hr (o := o) p hs he hd
      exact relatorConclusion_of_cyclic U hu
        (fun h => hr 1 2 le_rfl (h.trans (one_pow _).symm)) htop
    obtain ⟨χ, hχ, hw, hsplit⟩ := U.transporters_split r p.edges
      (T.pathSubgroup_generates w p.edges) hd
    refine relatorConclusion_of_character (T := U) hu hf hr (o := o) p hs he χ hχ hw hsplit ?_
    intro A _ V hv he' b hb z t hpath hedge hlt
    have hle : (U.edgeTransporters p.edges).ncard ≤ (T.edgeTransporters p.edges).ncard :=
      Set.ncard_le_ncard_of_injOn J.subtype (fun _ h => h) J.subtype_injective.injOn
        (ht.finite_transporters p)
    exact ih _ (hlt.trans_le (hle.trans hn)) hv he' hb t hpath hedge le_rfl

theorem relatorConclusion (hl : IsLocallyIndicable P)
    (ht : T.FreeOnEdges) {w : P} (hp : ∀ a : P, ∀ k : ℕ, 2 ≤ k → w ≠ a ^ k)
    {o : T.V} (p : T.graph.Walk o (w • o)) (hs : (p.append (T.smulWalk w p)).IsPath)
    (he : ∃ x y, s(x, y) ∈ p.edges) : T.RelatorConclusion w :=
  relatorConclusion_of_bound _ hl ht hp p hs he le_rfl


end B0192.TreeAction
