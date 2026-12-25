module

public import B0015.Gadgets.Clauses

@[expose] public section

namespace B0015.Search

abbrev Vec (n : ℕ) := Fin n → Bool

variable {ι : Type} {n : ℕ}

def partialXor (coef x : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => partialXor coef x j ^^ (if h : j < n then coef ⟨j,h⟩ && x ⟨j,h⟩ else false)

def parity (coef x : Fin n → Bool) : Bool := partialXor coef x n

theorem partialXor_succ (coef x : Fin n → Bool) (i : Fin n) :
    partialXor coef x (i.val + 1) = (partialXor coef x i.val ^^ (coef i && x i)) := by
  rw [partialXor, dite_eq_left i.isLt]

def prev (blind : ι) (out : Fin n → ι) : Fin n → ι
  | ⟨0, _⟩ => blind
  | ⟨j + 1, h⟩ => out ⟨j, Nat.lt_of_succ_lt h⟩

def lastIndex (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, by have := NeZero.ne n; omega⟩

@[simp] theorem lastIndex_succ (n : ℕ) [NeZero n] : (lastIndex n).val + 1 = n := by
  have := NeZero.ne n
  unfold lastIndex
  dsimp
  omega

def change (i : Fin n) (a : Vec n) : Vec n :=
  fun j => if i = j then !(a j) else a j

def changeEquiv (i : Fin n) : Vec n ≃ Vec n where
  toFun := change i
  invFun := change i
  left_inv a := by funext j; by_cases h : i = j <;> simp [change, h]
  right_inv a := by funext j; by_cases h : i = j <;> simp [change, h]

theorem partial_change (x a : Vec n) (i : Fin n) (j : ℕ) :
    partialXor (change i a) x j =
      (partialXor a x j ^^ (if i.val < j then x i else false)) := by
  induction j with
  | zero => simp [partialXor]
  | succ j ih =>
    rw [partialXor, partialXor, ih]
    by_cases hj : j < n
    · simp only [dite_eq_left hj]
      by_cases eq : i = (⟨j,hj⟩ : Fin n)
      · subst i
        simp only [change, ↓reduceIte, Nat.lt_succ_self, lt_self_iff_false, Bool.xor_false]
        cases a ⟨j,hj⟩ <;> cases x ⟨j,hj⟩ <;> simp
      · have diff : i.val ≠ j := fun h => eq (Fin.ext h)
        have before : i.val < j+1 ↔ i.val < j := by omega
        simp only [change, ite_eq_right eq, before]
        exact Bool.xor_right_comm _ _ _
    · have h : i.val < j := by omega
      simp [hj, h, h.trans (Nat.lt_succ_self _)]

theorem parity_change (x a : Vec n) (i : Fin n) :
    parity (change i a) x = (parity a x ^^ x i) := by
  simp [parity, partial_change, i.isLt]

theorem parity_xor (u v x : Vec n) :
    parity (fun i => u i ^^ v i) x = (parity u x ^^ parity v x) := by
  have step (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    rw [Bool.xor_assoc, Bool.xor_left_comm b c, ← Bool.xor_assoc]
  have add (l : ℕ) : partialXor (fun i => u i ^^ v i) x l =
      (partialXor u x l ^^ partialXor v x l) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      simp only [partialXor, ih]
      by_cases h : l < n
      · simp only [dite_eq_left h, Bool.and_xor_distrib_right]
        exact step ..
      · simp [h]
  exact add n

end B0015.Search
