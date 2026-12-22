module

public import B0013.Game

@[expose] public section

namespace B0013.Address

abbrev SelectorVar (m : ℕ) := Fin m ⊕ Fin (m+1)

variable {m : ℕ}

def chain (z : SelectorVar m → Bool) :=
  z (.inr (Fin.last m)) = false ∧
  ∀ i : Fin m, z (.inr i.castSucc) = false ∨ z (.inl i) = true ∨ z (.inr i.succ) = true

def select (z : SelectorVar m → Bool) := z (.inr 0) = true ∧ chain z

theorem reach {m : ℕ} {b : Fin m → Bool} {c : Fin (m+1) → Bool}
    (first : c 0 = true) (last : c (Fin.last m) = false)
    (step : ∀ i : Fin m, c i.castSucc = false ∨ b i = true ∨ c i.succ = true) :
    ∃ i, b i = true := by
  by_contra! no
  have all (i : ℕ) (hi : i ≤ m) : c ⟨i, by omega⟩ = true := by
    induction i with
    | zero => exact first
    | succ i ih =>
      let j : Fin m := ⟨i, hi⟩
      have prev : c j.castSucc = true := ih (by omega)
      exact ((step j).resolve_left (by simp [prev])).resolve_left (by simp [no])
  exact Bool.false_ne_true (last.symm.trans (all m le_rfl))

def point (i : Fin m) : SelectorVar m → Bool :=
  Sum.elim (fun j => decide (i = j)) (fun j => decide (j.val ≤ i.val))

theorem chosen (i : Fin m) : select (point i) := by
  refine ⟨by simp [point], by simp [point], fun j => ?_⟩
  simp [point]
  omega

theorem has_point {z : SelectorVar m → Bool} (h : select z) : ∃ i, z (.inl i) = true :=
  reach (c := fun i => z (.inr i)) h.1 h.2.1 h.2.2

end B0013.Address
