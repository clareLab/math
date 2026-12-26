module

public import B0137.Moments
public import B0137.Stabilization
public import B0046.Main

@[expose] public section

namespace B0137

open Statements B0046

variable {n : ℕ}

theorem rounds_stable_momentRank (F : CNF n) (k j : ℕ) :
    ∀ r, j + momentRank k (rounds F k j) + 1 ≤ r →
      rounds F k r = rounds F k (j + momentRank k (rounds F k j) + 1) := by
  rw [momentRank_eq]
  exact stable_from (fun T => consistencyClosure k (integerFilter k T))
    (fun _ => closure_sub k _)
    (fun _ hT => family_ext (fun U s h => (closure_sub k _ U s h).1)
      (closure_greatest (fun U s h => ⟨h, hT U s h⟩) (closure_consistent k _)))
    (rounds F k) (fun _ => rfl) j

theorem operator_stable_momentRank (F : CNF n) (k j : ℕ) :
    ∀ r, j + momentRank k ((operator k)^[j] (partialSolutions F k)) + 1 ≤ r →
      (operator k)^[r] (partialSolutions F k) =
        (operator k)^[j + momentRank k ((operator k)^[j] (partialSolutions F k)) + 1]
          (partialSolutions F k) := by
  rw [momentRank_eq]
  exact stable_from (operator k) (operator_sub k) (operator_fix k)
    (fun r => (operator k)^[r] (partialSolutions F k))
    (fun r => Function.iterate_succ_apply' _ _ _) j

theorem moment_rank_stabilization : MomentRankStabilization := by
  intro n k
  refine ⟨fun S => momentRank_le k S, fun F j => ⟨?_, ?_⟩⟩
  · rintro N rfl
    have hst := rounds_stable_momentRank F k j
    refine ⟨hst, fun hv hc => ?_, fun hn U s hs => hn ?_⟩
    · obtain ⟨T, hT, ⟨U, s, hs⟩, hcons, he⟩ := hc
      exact hv U s (sub_rounds hT hcons he _ U s hs)
    · have e := hst (j + momentRank k (rounds F k j) + 1 + 1) (by omega)
      refine ⟨_, rounds_sub_partialSolutions F k _, ⟨U, s, hs⟩, rounds_consistent F k _,
        fun V t ht => ?_⟩
      exact (closure_sub k _ V t (e ▸ ht)).2
  · rintro N rfl
    have hst := operator_stable_momentRank F k j
    refine ⟨hst, fun hv hc => ?_, fun hn U s hs => hn ?_⟩
    · obtain ⟨T, hT, ⟨U, s, hs⟩, hcons, he⟩ := hc
      exact hv U s (sub_operator_iterate hT hcons he _ U s hs)
    · have e := hst (j + momentRank k ((operator k)^[j] (partialSolutions F k)) + 1 + 1)
        (by omega)
      rw [Function.iterate_succ_apply'] at e
      exact consistent_of_operator_fix (operator_iterate_sub_partialSolutions F k _) e
        ⟨U, s, hs⟩

end B0137
