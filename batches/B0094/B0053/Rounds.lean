module

public import B0053.Statements.Main

@[expose] public section

namespace B0053

variable {n : ℕ}

theorem closure_sub (k : ℕ) (S : Family n) : Subfamily (consistencyClosure k S) S := by
  rintro U s ⟨T, hT, -, hs⟩
  exact hT U s hs

theorem closure_greatest {k : ℕ} {S T : Family n} (hT : Subfamily T S) (hc : Consistent k T) :
    Subfamily T (consistencyClosure k S) :=
  fun _ _ hs => ⟨T, hT, hc, hs⟩

theorem closure_consistent (k : ℕ) (S : Family n) :
    Consistent k (consistencyClosure k S) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨T, hT, ⟨hd, hf⟩, hs⟩
    exact ⟨T, hT, ⟨hd, hf⟩, hd U W h s hs⟩
  · rintro U s ⟨T, hT, ⟨hd, hf⟩, hs⟩ hU x
    obtain ⟨s', hs', hr⟩ := hf U s hs hU x
    exact ⟨s', ⟨T, hT, ⟨hd, hf⟩, hs'⟩, hr⟩

theorem rounds_zero (F : CNF n) (k : ℕ) :
    rounds F k 0 = consistencyClosure k (partialSolutions F k) := rfl

theorem rounds_succ (F : CNF n) (k r : ℕ) :
    rounds F k (r + 1) = consistencyClosure k (integerFilter k (rounds F k r)) := rfl

theorem rounds_consistent (F : CNF n) (k r : ℕ) : Consistent k (rounds F k r) := by
  cases r with
  | zero =>
    rw [rounds_zero]
    exact closure_consistent k _
  | succ r =>
    rw [rounds_succ]
    exact closure_consistent k _

theorem rounds_antitone (F : CNF n) (k r : ℕ) : Subfamily (rounds F k (r + 1)) (rounds F k r) := by
  intro U s hs
  rw [rounds_succ] at hs
  obtain ⟨h1, -⟩ := closure_sub k _ U s hs
  exact h1

theorem integerExtendable_mono {k : ℕ} {S S' : Family n} (h : Subfamily S S') {C : Finset (Fin n)}
    {s : Partial C} (hs : IntegerExtendable k S C s) : IntegerExtendable k S' C s := by
  obtain ⟨r, hsupp, hpin, hcomp⟩ := hs
  exact ⟨r, fun U t ht => h U t (hsupp U t ht), hpin, hcomp⟩

theorem sub_rounds_zero {F : CNF n} {k : ℕ} {T : Family n} (hT : Subfamily T (partialSolutions F k))
    (hc : Consistent k T) : Subfamily T (rounds F k 0) := by
  rw [rounds_zero]
  exact closure_greatest hT hc

theorem sub_rounds_succ {F : CNF n} {k r : ℕ} {T : Family n} (hT : Subfamily T (rounds F k r))
    (hc : Consistent k T) (he : ∀ U s, T U s → IntegerExtendable k (rounds F k r) U s) :
    Subfamily T (rounds F k (r + 1)) := by
  rw [rounds_succ]
  exact closure_greatest (fun U s hs => ⟨hT U s hs, he U s hs⟩) hc

theorem sub_rounds {F : CNF n} {k : ℕ} {T : Family n} (hT : Subfamily T (partialSolutions F k))
    (hc : Consistent k T) (he : ∀ U s, T U s → IntegerExtendable k T U s) :
    ∀ r, Subfamily T (rounds F k r) := by
  intro r
  induction r with
  | zero => exact sub_rounds_zero hT hc
  | succ r ih =>
    exact sub_rounds_succ ih hc fun U s hs => integerExtendable_mono ih (he U s hs)

end B0053
