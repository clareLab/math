module

public import B0087.Learning
public import B0087.Birkhoff

@[expose] public section

namespace B0087

open Finset Equiv Submodule

variable {I : Type} [DecidableEq I]

theorem mem_avoiding [Fintype I] {H : Finset (I × I)} {p : Perm I} :
    p ∈ avoiding H ↔ Avoids H p := by
  simp [avoiding]

theorem supportClosed_avoiding [Fintype I] (H : Finset (I × I)) :
    SupportClosed permVector (avoiding H) := by
  intro a ha
  rw [mem_avoiding]
  intro i hi
  obtain ⟨w, hw, hwc⟩ := ha (i, a i) (by rw [permVector_apply]; simp)
  rw [mem_avoiding] at hw
  have hwa : w i = a i := by
    by_contra hne
    exact hwc ((permVector_eq_zero_iff w (i, a i)).mpr hne)
  exact hw i (by rw [hwa]; exact hi)

theorem isLeast_of_supportClosed [Fintype I] [Nonempty I] {F : Finset (Perm I)} (hF : F.Nonempty)
    (hcl : SupportClosed permVector F) :
    IsLeast {q | CounterexamplesSuffice permVector F q} (spanFinrank permVector F - 1) :=
  subsetQueriesOnClosedSets (Perm I) (I × I) permVector permVector_binary permVector_ne_zero
    permVector_separate (fun _ hz hnn => mem_span_support_of_nonneg hz hnn) F hF hcl

end B0087
