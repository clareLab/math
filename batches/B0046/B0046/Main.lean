module

public import B0046.Closure
public import B0046.Rank

@[expose] public section

namespace B0046

open Statements

variable {n : ℕ}

theorem rounds_sub_partialSolutions (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily (rounds F k r) (partialSolutions F k)
  | 0 => closure_sub k _
  | r + 1 => fun U s h => rounds_sub_partialSolutions F k r U s (closure_sub k _ U s h).1

theorem rounds_consistent (F : CNF n) (k : ℕ) : ∀ r, Consistent k (rounds F k r)
  | 0 => closure_consistent k _
  | _ + 1 => closure_consistent k _

theorem sub_rounds {F : CNF n} {k : ℕ} {T : Family n} (hT : Subfamily T (partialSolutions F k))
    (hc : Consistent k T) (he : ∀ U s, T U s → IntegerExtendable k T U s) :
    ∀ r, Subfamily T (rounds F k r)
  | 0 => closure_greatest hT hc
  | r + 1 => closure_greatest (fun U s hs => ⟨sub_rounds hT hc he r U s hs,
      integerExtendable_mono (sub_rounds hT hc he r) (he U s hs)⟩) hc

theorem rounds_stable (F : CNF n) (k : ℕ) :
    ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      rounds F k r = rounds F k (∑ j ∈ Finset.range k, n.choose j + 1) :=
  stable_of_step (fun T => consistencyClosure k (integerFilter k T))
    (fun _ => closure_sub k _)
    (fun _ hT => family_ext (fun U s h => (closure_sub k _ U s h).1)
      (closure_greatest (fun U s h => ⟨h, hT U s h⟩) (closure_consistent k _)))
    (rounds F k) (fun _ => rfl)

theorem synchronous_rounds_stabilise : SynchronousRoundsStabilise := by
  intro n F k
  refine ⟨rounds_stable F k, fun hv hc => ?_, fun hn U s hs => hn ?_⟩
  · obtain ⟨T, hT, ⟨U, s, hs⟩, hcons, he⟩ := hc
    exact hv U s (sub_rounds hT hcons he _ U s hs)
  · have e := rounds_stable F k (∑ j ∈ Finset.range k, n.choose j + 1 + 1) (by omega)
    refine ⟨_, rounds_sub_partialSolutions F k _, ⟨U, s, hs⟩, rounds_consistent F k _,
      fun V t ht => ?_⟩
    exact (closure_sub k _ V t (e ▸ ht)).2

theorem operator_sub (k : ℕ) (T : Family n) : Subfamily (operator k T) (integerFilter k T) :=
  fun _ _ h => ⟨h.1, h.2.1⟩

theorem operator_fix (k : ℕ) (T : Family n)
    (hT : ∀ U s, operator k T U s → IntegerExtendable k (operator k T) U s) :
    operator k (operator k T) = operator k T :=
  family_ext (fun _ _ h => h.1) fun C s h => ⟨h, hT C s h, fun hC x =>
    exists_extension_of_integerExtendable (Finset.subset_insert x C)
      ((Finset.card_insert_le x C).trans (by omega)) (hT C s h)⟩

theorem operator_iterate_sub_partialSolutions (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily ((operator k)^[r] (partialSolutions F k)) (partialSolutions F k)
  | 0 => fun _ _ h => h
  | r + 1 => fun U s h => by
    rw [Function.iterate_succ_apply'] at h
    exact operator_iterate_sub_partialSolutions F k r U s h.1

theorem sub_operator_iterate {F : CNF n} {k : ℕ} {T : Family n}
    (hT : Subfamily T (partialSolutions F k)) (hc : Consistent k T)
    (he : ∀ U s, T U s → IntegerExtendable k T U s) :
    ∀ r, Subfamily T ((operator k)^[r] (partialSolutions F k))
  | 0 => hT
  | r + 1 => fun C s hs => by
    rw [Function.iterate_succ_apply']
    have ih := sub_operator_iterate hT hc he r
    refine ⟨ih C s hs, integerExtendable_mono ih (he C s hs), fun hC x => ?_⟩
    obtain ⟨s', hs', e⟩ := hc.2 C s hs hC x
    exact ⟨s', ih _ s' hs', e⟩

theorem consistent_of_operator_fix {F : CNF n} {k : ℕ} {T : Family n}
    (hL : Subfamily T (partialSolutions F k)) (e : operator k T = T) (hne : ∃ U s, T U s) :
    CohomologicallyConsistent F k := by
  have hmem : ∀ V t, T V t → operator k T V t := fun V t h => by rwa [e]
  refine ⟨T, hL, hne, ⟨fun V W h t ht => ?_, fun V t ht hV x => (hmem V t ht).2.2 hV x⟩,
    fun V t ht => (hmem V t ht).2.1⟩
  exact mem_of_integerExtendable h (hL W t ht).1 (hmem W t ht).2.1

theorem operator_iterates_stabilise : OperatorIteratesStabilise := by
  intro n F k
  have hS : ∀ r, (operator k)^[r + 1] (partialSolutions F k) =
      operator k ((operator k)^[r] (partialSolutions F k)) := fun r =>
    Function.iterate_succ_apply' _ _ _
  have hst := stable_of_step (operator k) (operator_sub k) (operator_fix k)
    (fun r => (operator k)^[r] (partialSolutions F k)) hS
  refine ⟨hst, fun hv hc => ?_, fun hn U s hs => hn ?_⟩
  · obtain ⟨T, hT, ⟨U, s, hs⟩, hcons, he⟩ := hc
    exact hv U s (sub_operator_iterate hT hcons he _ U s hs)
  · have e := hst (∑ j ∈ Finset.range k, n.choose j + 1 + 1) (by omega)
    rw [hS] at e
    exact consistent_of_operator_fix (operator_iterate_sub_partialSolutions F k _) e ⟨U, s, hs⟩

end B0046
