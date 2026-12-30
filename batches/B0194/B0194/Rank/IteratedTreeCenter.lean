module

public import B0194.Rank.ClassTCenter
public import B0194.Rank.CenterSelection
public import B0194.Rank.ElementaryAbelianCenter

@[expose] public noncomputable section

namespace B0194

universe u

theorem CenterValuedAtiyah.denominator {G : Type*} [Group G] (h : CenterValuedAtiyah ⊤ G)
    {d : ℕ} (hd : IsLcmFiniteSubgroupOrders G d) : RankDenominator G d := by
  intro m n A
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
  exact tau_integral_of_rankGroup_eq _ hd (h.rankGroup_eq.trans
    (finiteOrderGroup_eq_zmultiples hd)) B

theorem CenterValuedAtiyah.rankGroup_subfield {G : Type*} [Group G]
    (h : CenterValuedAtiyah ⊤ G) (k : Subfield ℂ) : rankGroup k G = finiteOrderGroup G :=
  le_antisymm ((rankGroup_le_complex k).trans h.rankGroup_eq.le) (finiteOrderGroup_le_rankGroup k)

theorem iteratedTreeCenterRanks : Statements.IteratedTreeCenterRanks.{u} := by
  intro G _ hg
  have hc : CenterValuedAtiyah ⊤ G := by
    refine hg (fun H _ => CenterValuedAtiyah ⊤ H) (centerValuedAtiyah_isoClosed ⊤)
      (fun H _ _ => discreteCenterRanks_finite.1)
      (fun H _ ha hi => (integralRanks_of_amenable_indicable ha hi).centerValuedAtiyah ⊤)
      (centerValuedAtiyah_unionClosed ⊤) ?_
    intro H _ T hv ht
    rcases ht with hf | h
    · exact centerValuedAtiyah_finite_edges T hf hv
    refine TreeAction.centerValuedAtiyah_of_coamenableEdges (T := T) fun v => ⟨hv v, ?_⟩
    rcases h v with ha | ⟨⟨d, hd⟩, he⟩
    · exact Or.inl ha
    exact Or.inr ⟨⟨d, hd.1, (hv v).denominator hd⟩, he⟩
  refine ⟨hc, fun k => ⟨hc.rankGroup_subfield k, ?_, ?_⟩⟩
  · intro d hd
    have he := (hc.rankGroup_subfield k).trans (finiteOrderGroup_eq_zmultiples hd)
    exact ⟨fun _ _ => tau_integral_of_rankGroup_eq k hd he, he⟩
  · rintro (hi | he)
    · exact centerValuedAtiyah_of_infinite_conjugacy_classes hi (hc.rankGroup_subfield k)
    · exact hc.of_exponent_two he k

end B0194
