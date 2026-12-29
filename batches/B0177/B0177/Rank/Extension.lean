module

public import B0177.Main
public import B0177.Realization.Criterion

public section

namespace B0177

universe u

theorem minimal_regular_rank {R : Type u} [Ring R] (r : SylvesterRank R) :
    ∃ s : SylvesterRank R, s.IsRegular ∧ s ≤ r ∧
      (∀ t : SylvesterRank R, t ≤ s → s ≤ t) ∧
      ∀ (n : ℕ) (e : RM R n n), e * e = e → s.rank e = r.rank e := by
  obtain ⟨m, hm, hmin⟩ := r.exists_minimal_rank_le
  obtain ⟨s, hs, hsm, _⟩ := regularRankBelow R m
  have h : s ≤ m := SylvesterRank.le_iff.2 hsm
  have hsr := h.trans hm
  refine ⟨s, hs, hsr, fun t ht => h.trans (hmin t (ht.trans h)), fun n e he => ?_⟩
  exact SylvesterRank.rank_eq_of_le_of_mul_self_eq (SylvesterRank.le_iff.1 hsr) e he

theorem SylvesterRank.isRegular_of_minimal {R : Type u} [Ring R] {s : SylvesterRank R}
    (hs : ∀ t : SylvesterRank R, t ≤ s → s ≤ t) : s.IsRegular := by
  obtain ⟨t, ⟨U, _, w, f, hU, hf⟩, hts, _⟩ := regularRankBelow R s
  have hst := SylvesterRank.le_iff.1 (hs t (SylvesterRank.le_iff.2 hts))
  exact ⟨U, inferInstance, w, f, hU, fun A => (hf A).trans (le_antisymm (hts _ _ A) (hst _ _ A))⟩

theorem regularExtensions : Statements.RegularExtensions.{u} := by
  intro R _
  refine ⟨rankConditionIffRegularTarget R, fun _ => simpleRingRegularEmbedding R,
    fun _ _ => (rankConditionIffRegularTarget R).1 inferInstance, ?_, minimal_regular_rank,
    fun _ => SylvesterRank.isRegular_of_minimal,
    fun _ _ h _ e he => SylvesterRank.rank_eq_of_le_of_mul_self_eq (SylvesterRank.le_iff.1 h) e he⟩
  intro χ
  obtain ⟨r, hr⟩ := projectiveState_extension R χ
  obtain ⟨s, hs, _, hm, he⟩ := minimal_regular_rank r
  exact ⟨s, hs, hm, fun n e h => (he n e h).trans (hr n e h)⟩

end B0177
