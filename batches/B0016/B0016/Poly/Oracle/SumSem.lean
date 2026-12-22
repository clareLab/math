module

public import B0016.Poly.Oracle.SumXorDefs

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Gen

variable {L : ℕ → List ℕ}

theorem sumE_sem (n f : Ex) (β : List ℕ) (g : ℕ → ℕ)
    (hf : ∀ i < n.sem L β, ∀ a, f.sem L (i :: a :: β) = g i) :
    (sumE n f).sem L β = ((List.range (n.sem L β)).map g).sum := by
  simp only [sumE, Ex.sem]
  rw [dfold_congr _ (fun i a => a + g i) _ (fun i hi a => by
    simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hf i hi a]),
    dfold_sum, zero_add]

end Gen

end B0016.Poly
