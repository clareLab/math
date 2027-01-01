module

public import B0177.Rank.Minimal
public import B0177.Comparison.State
public import B0177.Criteria

@[expose] public section

namespace B0177

universe u

theorem regularRankBelow_of_forall_isRegular
    (h : ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
      (∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) → r.IsRegular) :
    Criteria.RegularRankBelow.{u} := by
  intro R _ r
  obtain ⟨s, hs, he, hc⟩ := r.exists_rank_le_rankOf_sq_eq
  exact ⟨s, h R s fun p _ => hc p, hs, he⟩

theorem regularProjectiveStateExtension_of_forall_isRegular
    (h : ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
      (∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) → r.IsRegular) :
    Criteria.RegularProjectiveStateExtension.{u} := by
  intro R _ χ
  obtain ⟨r, hr⟩ := exists_sylvesterRank_extending_state χ
  obtain ⟨s, _, he, hc⟩ := r.exists_rank_le_rankOf_sq_eq
  exact ⟨s, h R s fun p _ => hc p, fun n e hee => (he n e hee).trans (hr n e hee)⟩

end B0177
