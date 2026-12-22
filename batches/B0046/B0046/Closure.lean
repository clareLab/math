module

public import B0046.Statements.Main

@[expose] public section

namespace B0046

variable {n : ℕ}

theorem family_ext {S T : Family n} (h : Subfamily S T) (h' : Subfamily T S) : S = T :=
  funext fun U => funext fun s => propext ⟨h U s, h' U s⟩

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

theorem integerExtendable_mono {k : ℕ} {S S' : Family n} (h : Subfamily S S') {C : Finset (Fin n)}
    {s : Partial C} (hs : IntegerExtendable k S C s) : IntegerExtendable k S' C s := by
  obtain ⟨r, hsupp, hpin, hcomp⟩ := hs
  exact ⟨r, fun U t ht => h U t (hsupp U t ht), hpin, hcomp⟩

end B0046
