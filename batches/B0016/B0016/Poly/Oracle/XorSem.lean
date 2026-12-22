module

public import B0016.Poly.Oracle.SumSem
public import B0016.Defs.Vec

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

theorem one_testBit (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k => simp [Nat.testBit_succ]

theorem xorN_sem {L : ℕ → List ℕ} {d : ℕ} (hd : DOK L d) (a b : Ex) (β : List ℕ) :
    (xorN a b).sem L β = bsum d (fun k => (a.sem L β).testBit k ^^ (b.sem L β).testBit k) := by
  rw [xorN, bsum_sem hd _ _ β _ (fun k hk acc => ?_) (by rw [dE_sem hd]; omega), dE_sem hd]
  rw [dE_sem hd] at hk
  rw [xor_sem, tb_sem hd _ _ _ (by simp [Ex.sem]; omega),
    tb_sem hd _ _ _ (by simp [Ex.sem]; omega)]
  simp [sem_lift2, Ex.sem]

end B0016.Poly
