module

public import B0053.Systems
public import B0053.Rounds
public import B0094.Statements.Main
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace B0094

open B0053

variable {n k : ℕ}

theorem deletionRun_sub {T₀ T : Family n} {g : ℕ} (h : DeletionRun k T₀ T g) :
    Subfamily T T₀ := by
  induction h with
  | start => exact fun _ _ h => h
  | delete _ _ _ _ _ ih => exact fun U u hu => ih U u hu.1

theorem not_mem_of_not_operator {T S : Family n} {C : Finset (Fin n)} {s : Partial C}
    (hs : T C s) (he : IntegerExtendable k T C s) (hop : ¬ operator k T C s)
    (hST : Subfamily S T) (hS : Consistent k S) : ¬ S C s := by
  intro hSs
  apply hop
  refine ⟨hs, he, fun hlt x => ?_⟩
  obtain ⟨s', hs', hr⟩ := hS.2 C s hSs hlt x
  exact ⟨s', hST _ s' hs', hr⟩

theorem subfamily_erase {T S : Family n} {C : Finset (Fin n)} {s : Partial C}
    (hST : Subfamily S T) (hs : ¬ S C s) :
    Subfamily S fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩ := by
  intro U u hu
  refine ⟨hST U u hu, fun e => ?_⟩
  cases e
  exact hs hu

theorem marginal_delta {U W : Finset (Fin n)} (h : U ⊆ W) (p : Partial W) (s : Partial U) :
    marginal h (fun t => if t = p then (1 : ℤ) else 0) s = if restrict h p = s then 1 else 0 := by
  unfold marginal
  rw [Finset.sum_eq_single p]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

theorem consistent_of_operator {S : Family n} (hS : ∀ C s, S C s → C.card ≤ k)
    (hop : ∀ C s, S C s → operator k S C s) : Consistent k S := by
  refine ⟨?_, fun C s hs hlt x => (hop C s hs).2.2 hlt x⟩
  intro U W h s hs
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable (hop W s hs).2.1
  refine hsupp U _ ?_
  have e := congrFun (hcomp U W h (hS W s hs)) (restrict h s)
  rw [← e]
  have hr : r W = fun t => if t = s then (1 : ℤ) else 0 := funext hpin
  rw [hr, marginal_delta]
  simp

noncomputable def memberSet (S : Family n) : Finset (Σ U : Finset (Fin n), Partial U) := by
  classical
  exact Finset.univ.filter fun p => S p.1 p.2

theorem mem_memberSet {S : Family n} {p : Σ U : Finset (Fin n), Partial U} :
    p ∈ memberSet S ↔ S p.1 p.2 := by
  unfold memberSet
  simp

theorem exists_deletionRun_fixed (T₀ : Family n) :
    ∃ (T : Family n) (g : ℕ), DeletionRun k T₀ T g ∧
      ∀ C s, T C s → operator k T C s := by
  have key : ∀ (d : ℕ) (T : Family n) (g : ℕ), (memberSet T).card ≤ d →
      DeletionRun k T₀ T g →
      ∃ (T' : Family n) (g' : ℕ), DeletionRun k T₀ T' g' ∧
        ∀ C s, T' C s → operator k T' C s := by
    intro d
    induction d with
    | zero =>
      intro T g hd hr
      refine ⟨T, g, hr, fun C s hs => absurd hd ?_⟩
      rw [Nat.le_zero, Finset.card_eq_zero]
      exact Finset.ne_empty_of_mem ((mem_memberSet (p := ⟨C, s⟩)).2 hs)
    | succ d ih =>
      intro T g hd hr
      by_cases hall : ∀ C s, T C s → operator k T C s
      · exact ⟨T, g, hr, hall⟩
      push Not at hall
      obtain ⟨C, s, hs, hop⟩ := hall
      refine ih _ _ ?_ (DeletionRun.delete C s hr hs hop)
      have hsub : memberSet (fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩) ⊂
          memberSet T := by
        refine (Finset.ssubset_iff_of_subset fun p hp =>
          mem_memberSet.2 (mem_memberSet.1 hp).1).2 ⟨⟨C, s⟩, mem_memberSet.2 hs, fun hm => ?_⟩
        exact (mem_memberSet.1 hm).2 rfl
      have := Finset.card_lt_card hsub
      omega
  exact key _ T₀ 0 le_rfl DeletionRun.start

theorem vanishes_of_testRun {F : CNF n} {T : Family n} {q f : ℕ}
    (hr : TestRun k (rounds F k 0) T q f) (hv : Vanishes T) {S : Family n}
    (hSF : Subfamily S (partialSolutions F k)) (hS : Consistent k S)
    (he : ∀ C s, S C s → IntegerExtendable k S C s) : Vanishes S := by
  have key : Subfamily S T := by
    clear hv
    induction hr with
    | start => exact sub_rounds_zero hSF hS
    | pass _ _ _ _ _ ih => exact ih
    | @fail T' q' f' C s _ _ hfail ih =>
      refine closure_greatest (subfamily_erase ih fun hs => hfail ?_) hS
      exact integerExtendable_mono ih (he C s hs)
  exact fun U s hs => hv U s (key U s hs)

theorem exists_deletionRun_vanishes {F : CNF n} {T : Family n} {q f : ℕ}
    (hr : TestRun k (rounds F k 0) T q f) (hv : Vanishes T) :
    ∃ (T' : Family n) (g : ℕ), DeletionRun k (partialSolutions F k) T' g ∧
      Vanishes T' := by
  obtain ⟨T', g, hr', hfix⟩ := exists_deletionRun_fixed (k := k) (partialSolutions F k)
  have hsub := deletionRun_sub hr'
  refine ⟨T', g, hr', vanishes_of_testRun hr hv hsub ?_ fun C s hs => (hfix C s hs).2.1⟩
  exact consistent_of_operator (fun C s hs => (hsub C s hs).1) hfix

end B0094
