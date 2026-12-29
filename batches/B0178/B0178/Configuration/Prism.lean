module

public import B0178.Configuration.PartialLinearSpace
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace B0178

def chainKinds (n : ℕ) : List Bool :=
  if n ≤ 1 then [] else chainKinds (n / 2) ++ (false :: if n % 2 = 1 then [true] else [])
termination_by n
decreasing_by omega

def chainExponent (s : List Bool) : ℕ := s.foldl (fun e b => if b then e + 1 else 2 * e) 1

theorem chainExponent_chainKinds {n : ℕ} (hn : 1 ≤ n) : chainExponent (chainKinds n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [chainKinds]
    by_cases h : n ≤ 1
    · simp only [h, ↓reduceIte, chainExponent, List.foldl_nil]
      omega
    · have h2 := ih (n / 2) (by omega) (by omega)
      simp only [h, ↓reduceIte]
      unfold chainExponent at h2 ⊢
      rw [List.foldl_append, h2]
      by_cases hodd : n % 2 = 1
      · simp [hodd]
        omega
      · simp [hodd]
        omega

theorem chainKinds_length_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (chainKinds n).length := by
  rw [chainKinds]
  simp [show ¬ n ≤ 1 by omega]

def prismSize (N : ℕ) : ℕ := 4 * N + 8

def IsMissing (N : ℕ) (i : Fin (prismSize N)) : Prop :=
  i.val % 4 = 0 ∧ 4 ≤ i.val ∧ i.val ≤ 4 * N

instance (N : ℕ) : DecidablePred (IsMissing N) := fun i => by
  unfold IsMissing
  infer_instance

def prismZero (N : ℕ) : Fin (prismSize N) := ⟨0, by unfold prismSize; omega⟩

def prismNext {N : ℕ} (i : Fin (prismSize N)) : Fin (prismSize N) :=
  if h : i.val + 1 < prismSize N then ⟨i.val + 1, h⟩ else prismZero N

def prismPrev {N : ℕ} (i : Fin (prismSize N)) : Fin (prismSize N) :=
  if i.val = 0 then ⟨prismSize N - 1, by unfold prismSize; omega⟩ else ⟨i.val - 1, by omega⟩

abbrev PrismParam (N : ℕ) := {i : Fin (prismSize N) // ¬ IsMissing N i ∧ i.val ≠ 1} ⊕ Fin 2

inductive PrismPoint (N l : ℕ) where
  | P | A | B | Z0 | X1
  | rung (i : {i : Fin (prismSize N) // ¬ IsMissing N i})
  | edge (c : Fin 2) (i : Fin (prismSize N))
  | base (c : Fin 2)
  | power (q : PrismParam N) (k : Fin ((chainKinds l).length - 1))
  | gate (q : PrismParam N) (k : Fin (chainKinds l).length) (g : Fin 5)
  deriving DecidableEq, Fintype

namespace PrismPoint

variable {N l : ℕ}

def ofParam : PrismParam N → PrismPoint N l
  | .inl i => rung ⟨i.1, i.2.1⟩
  | .inr c => base c

def xVertex (c : Fin 2) (i : Fin (prismSize N)) : PrismPoint N l :=
  if h : IsMissing N i then (if c = 0 then X1 else A) else rung ⟨i, h⟩

def chainOut (q : PrismParam N) (k : Fin (chainKinds l).length) : PrismPoint N l :=
  if h : k.val + 1 < (chainKinds l).length then power q ⟨k.val, by omega⟩ else X1

def chainIn₁ (q : PrismParam N) (k : Fin (chainKinds l).length) : PrismPoint N l :=
  if h : k.val = 0 then ofParam q else chainOut q ⟨k.val - 1, by omega⟩

def chainIn₂ (q : PrismParam N) (k : Fin (chainKinds l).length) : PrismPoint N l :=
  if (chainKinds l).get k then ofParam q else chainIn₁ q k

@[simp] theorem ofParam_ne_P (q : PrismParam N) : (ofParam q : PrismPoint N l) ≠ P := by
  cases q <;> simp [ofParam]

@[simp] theorem ofParam_ne_A (q : PrismParam N) : (ofParam q : PrismPoint N l) ≠ A := by
  cases q <;> simp [ofParam]

@[simp] theorem ofParam_ne_X1 (q : PrismParam N) : (ofParam q : PrismPoint N l) ≠ X1 := by
  cases q <;> simp [ofParam]

@[simp] theorem ofParam_ne_power (q q' : PrismParam N) (k) :
    (ofParam q : PrismPoint N l) ≠ power q' k := by
  cases q <;> simp [ofParam]

@[simp] theorem chainOut_ne_P (q : PrismParam N) (k) : (chainOut q k : PrismPoint N l) ≠ P := by
  unfold chainOut
  split_ifs <;> simp

@[simp] theorem chainOut_ne_A (q : PrismParam N) (k) : (chainOut q k : PrismPoint N l) ≠ A := by
  unfold chainOut
  split_ifs <;> simp

theorem chainOut_eq_power {q : PrismParam N} {k : Fin (chainKinds l).length}
    (h : k.val + 1 < (chainKinds l).length) : chainOut q k = power q ⟨k.val, by omega⟩ := by
  unfold chainOut
  simp [h]

@[simp] theorem chainIn₁_ne_P (q : PrismParam N) (k) : (chainIn₁ q k : PrismPoint N l) ≠ P := by
  unfold chainIn₁
  split_ifs <;> simp

@[simp] theorem chainIn₁_ne_A (q : PrismParam N) (k) : (chainIn₁ q k : PrismPoint N l) ≠ A := by
  unfold chainIn₁
  split_ifs <;> simp

@[simp] theorem chainIn₁_ne_X1 (q : PrismParam N) (k) : (chainIn₁ q k : PrismPoint N l) ≠ X1 := by
  unfold chainIn₁
  split_ifs with h
  · simp
  · rw [chainOut_eq_power (by show k.val - 1 + 1 < (chainKinds l).length; omega)]
    simp

@[simp] theorem chainIn₂_ne_P (q : PrismParam N) (k) : (chainIn₂ q k : PrismPoint N l) ≠ P := by
  unfold chainIn₂
  split_ifs <;> simp

@[simp] theorem chainIn₂_ne_A (q : PrismParam N) (k) : (chainIn₂ q k : PrismPoint N l) ≠ A := by
  unfold chainIn₂
  split_ifs <;> simp

@[simp] theorem chainIn₂_ne_X1 (q : PrismParam N) (k) : (chainIn₂ q k : PrismPoint N l) ≠ X1 := by
  unfold chainIn₂
  split_ifs <;> simp

theorem chainIn₁_ne_chainOut (q : PrismParam N) (k) :
    (chainIn₁ q k : PrismPoint N l) ≠ chainOut q k := by
  unfold chainIn₁
  split_ifs with h
  · unfold chainOut
    split_ifs <;> simp
  · rw [chainOut_eq_power (by show k.val - 1 + 1 < (chainKinds l).length; omega)]
    unfold chainOut
    split_ifs with h'
    · simp only [ne_eq, power.injEq, true_and]
      intro h''
      have := congrArg Fin.val h''
      simp only at this
      omega
    · simp

theorem chainIn₂_ne_chainOut (q : PrismParam N) (k) :
    (chainIn₂ q k : PrismPoint N l) ≠ chainOut q k := by
  unfold chainIn₂
  split_ifs
  · unfold chainOut
    split_ifs <;> simp
  · exact chainIn₁_ne_chainOut q k

end PrismPoint

theorem prismPrev_val {N : ℕ} (i : Fin (prismSize N)) :
    (prismPrev i).val = if i.val = 0 then prismSize N - 1 else i.val - 1 := by
  unfold prismPrev
  split_ifs <;> rfl

theorem prismNext_val {N : ℕ} (i : Fin (prismSize N)) :
    (prismNext i).val = if i.val + 1 < prismSize N then i.val + 1 else 0 := by
  unfold prismNext prismZero
  split_ifs <;> rfl

theorem prismNext_prismPrev {N : ℕ} (i : Fin (prismSize N)) : prismNext (prismPrev i) = i := by
  apply Fin.ext
  rw [prismNext_val, prismPrev_val]
  have := i.2
  unfold prismSize at *
  split_ifs <;> omega

theorem prismPrev_prismNext {N : ℕ} (i : Fin (prismSize N)) : prismPrev (prismNext i) = i := by
  apply Fin.ext
  have hi := i.2
  by_cases h : i.val + 1 < prismSize N
  · have e : (prismNext i).val = i.val + 1 := by
      rw [prismNext_val]
      simp [h]
    rw [prismPrev_val, e]
    simp
  · have e : (prismNext i).val = 0 := by
      rw [prismNext_val]
      simp [h]
    rw [prismPrev_val, e]
    simp only [↓reduceIte]
    omega

theorem prismPrev_ne {N : ℕ} (i : Fin (prismSize N)) : prismPrev i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [prismPrev_val] at h'
  have := i.2
  unfold prismSize at *
  split_ifs at h' <;> omega

theorem prismNext_ne_prismPrev {N : ℕ} (i : Fin (prismSize N)) : prismNext i ≠ prismPrev i := by
  intro h
  have h' := congrArg Fin.val h
  rw [prismPrev_val, prismNext_val] at h'
  have := i.2
  unfold prismSize at *
  split_ifs at h' <;> omega

theorem parity_prismNext {N : ℕ} (i : Fin (prismSize N)) :
    (prismNext i).val % 2 = (i.val + 1) % 2 := by
  rw [prismNext_val]
  have := i.2
  unfold prismSize at *
  split_ifs <;> omega

theorem parity_prismPrev {N : ℕ} (i : Fin (prismSize N)) :
    (prismPrev i).val % 2 = (i.val + 1) % 2 := by
  rw [prismPrev_val]
  have := i.2
  unfold prismSize at *
  split_ifs <;> omega

theorem not_isMissing_prismPrev {N : ℕ} {i : Fin (prismSize N)} (h : IsMissing N i) :
    ¬ IsMissing N (prismPrev i) := by
  unfold IsMissing at *
  rw [prismPrev_val]
  have := i.2
  unfold prismSize at *
  split_ifs <;> omega

theorem not_isMissing_prismNext {N : ℕ} {i : Fin (prismSize N)} (h : IsMissing N i) :
    ¬ IsMissing N (prismNext i) := by
  unfold IsMissing at *
  rw [prismNext_val]
  have := i.2
  unfold prismSize at *
  split_ifs <;> omega

theorem not_isMissing_prismZero (N : ℕ) : ¬ IsMissing N (prismZero N) := by
  unfold IsMissing prismZero
  simp

theorem ne_prismNext_of_parity {N : ℕ} {i j : Fin (prismSize N)} (h : j.val % 2 = i.val % 2) :
    j ≠ prismNext i := by
  intro hj
  have := parity_prismNext i
  rw [← hj] at this
  omega

inductive PrismLine (N l : ℕ) where
  | X | Y | Z | AB
  | vertex (c : Fin 2) (i : Fin (prismSize N))
  | transfer (c : Fin 2)
  | gateU (q : PrismParam N) (k : Fin (chainKinds l).length)
  | gateV (q : PrismParam N) (k : Fin (chainKinds l).length)
  | gate1 (q : PrismParam N) (k : Fin (chainKinds l).length)
  | gateX (q : PrismParam N) (k : Fin (chainKinds l).length)
  | gateY (q : PrismParam N) (k : Fin (chainKinds l).length)
  | gateZ (q : PrismParam N) (k : Fin (chainKinds l).length)
  deriving DecidableEq

namespace PrismLine

variable {N l : ℕ}

open PrismPoint

def Mem : PrismLine N l → PrismPoint N l → Prop
  | .X, .P => True
  | .X, .A => True
  | .X, .X1 => True
  | .X, .rung _ => True
  | .X, .base _ => True
  | .X, .power _ _ => True
  | .Y, .P => True
  | .Y, .B => True
  | .Y, .edge _ i => i.val % 2 = 0
  | .Z, .P => True
  | .Z, .Z0 => True
  | .Z, .edge _ i => i.val % 2 = 1
  | .AB, .A => True
  | .AB, .B => True
  | .AB, .Z0 => True
  | .vertex c i, p => p = xVertex c i ∨ p = edge c (prismPrev i) ∨ p = edge c i
  | .transfer c, p => p = base c ∨ p = edge c (prismZero N) ∨ p = Z0
  | .gateU q k, p => p = gate q k 0 ∨ p = gate q k 1 ∨ p = gate q k 2 ∨ p = A
  | .gateV q k, p => p = gate q k 0 ∨ p = gate q k 3 ∨ p = gate q k 4 ∨ p = P
  | .gate1 q k, p => p = gate q k 1 ∨ p = gate q k 3 ∨ p = X1
  | .gateX q k, p => p = gate q k 2 ∨ p = gate q k 3 ∨ p = chainIn₁ q k
  | .gateY q k, p => p = gate q k 1 ∨ p = gate q k 4 ∨ p = chainIn₂ q k
  | .gateZ q k, p => p = gate q k 2 ∨ p = gate q k 4 ∨ p = chainOut q k
  | _, _ => False

end PrismLine

namespace PrismPoint

variable {N l : ℕ}

def gateLine (q : PrismParam N) (k : Fin (chainKinds l).length) (g : Fin 5)
    (x : PrismPoint N l) : Option (PrismLine N l) :=
  if (g = 0 ∨ g = 1 ∨ g = 2) ∧ x = A then some (.gateU q k)
  else if (g = 0 ∨ g = 3 ∨ g = 4) ∧ x = P then some (.gateV q k)
  else if (g = 1 ∨ g = 3) ∧ x = X1 then some (.gate1 q k)
  else if (g = 2 ∨ g = 3) ∧ x = chainIn₁ q k then some (.gateX q k)
  else if (g = 1 ∨ g = 4) ∧ x = chainIn₂ q k then some (.gateY q k)
  else if (g = 2 ∨ g = 4) ∧ x = chainOut q k then some (.gateZ q k)
  else none

def gatePair (q : PrismParam N) (k : Fin (chainKinds l).length) (g g' : Fin 5) :
    Option (PrismLine N l) :=
  if (g = 0 ∨ g = 1 ∨ g = 2) ∧ (g' = 0 ∨ g' = 1 ∨ g' = 2) then some (.gateU q k)
  else if (g = 0 ∨ g = 3 ∨ g = 4) ∧ (g' = 0 ∨ g' = 3 ∨ g' = 4) then some (.gateV q k)
  else if (g = 1 ∧ g' = 3) ∨ (g = 3 ∧ g' = 1) then some (.gate1 q k)
  else if (g = 2 ∧ g' = 3) ∨ (g = 3 ∧ g' = 2) then some (.gateX q k)
  else if (g = 1 ∧ g' = 4) ∨ (g = 4 ∧ g' = 1) then some (.gateY q k)
  else if (g = 2 ∧ g' = 4) ∨ (g = 4 ∧ g' = 2) then some (.gateZ q k)
  else none

def vertexThrough (c : Fin 2) (i : Fin (prismSize N)) : Option (PrismLine N l) :=
  if IsMissing N i then some (.vertex c i)
  else if IsMissing N (prismNext i) then some (.vertex c (prismNext i)) else none

def lineThrough₀ : PrismPoint N l → PrismPoint N l → Option (PrismLine N l)
  | .P, .A => some .X
  | .P, .B => some .Y
  | .P, .Z0 => some .Z
  | .P, .X1 => some .X
  | .P, .rung _ => some .X
  | .P, .edge _ i => if i.val % 2 = 0 then some .Y else some .Z
  | .P, .base _ => some .X
  | .P, .power _ _ => some .X
  | .P, .gate q k g => gateLine q k g P
  | .A, .B => some .AB
  | .A, .Z0 => some .AB
  | .A, .X1 => some .X
  | .A, .rung _ => some .X
  | .A, .edge c i => if c = 1 then vertexThrough c i else none
  | .A, .base _ => some .X
  | .A, .power _ _ => some .X
  | .A, .gate q k g => gateLine q k g A
  | .B, .Z0 => some .AB
  | .B, .edge _ i => if i.val % 2 = 0 then some .Y else none
  | .Z0, .edge c i =>
    if i.val % 2 = 1 then some .Z else if i = prismZero N then some (.transfer c) else none
  | .Z0, .base c => some (.transfer c)
  | .X1, .rung _ => some .X
  | .X1, .edge c i => if c = 0 then vertexThrough c i else none
  | .X1, .base _ => some .X
  | .X1, .power _ _ => some .X
  | .X1, .gate q k g => gateLine q k g X1
  | .rung _, .rung _ => some .X
  | .rung i, .edge c j => if j = i.1 ∨ j = prismPrev i.1 then some (.vertex c i.1) else none
  | .rung _, .base _ => some .X
  | .rung _, .power _ _ => some .X
  | .rung i, .gate q k g => gateLine q k g (rung i)
  | .edge c i, .edge c' j =>
    if c = c' ∧ j = prismNext i then some (.vertex c j)
    else if c = c' ∧ i = prismNext j then some (.vertex c i)
    else if i.val % 2 = 0 ∧ j.val % 2 = 0 then some .Y
    else if i.val % 2 = 1 ∧ j.val % 2 = 1 then some .Z else none
  | .edge c i, .base c' => if c = c' ∧ i = prismZero N then some (.transfer c) else none
  | .base _, .base _ => some .X
  | .base _, .power _ _ => some .X
  | .base c, .gate q k g => gateLine q k g (base c)
  | .power _ _, .power _ _ => some .X
  | .power q' k', .gate q k g => gateLine q k g (power q' k')
  | .gate q k g, .gate q' k' g' => if q = q' ∧ k = k' then gatePair q k g g' else none
  | _, _ => none

def lineThrough (a b : PrismPoint N l) : Option (PrismLine N l) :=
  (lineThrough₀ a b).or (lineThrough₀ b a)

def IsLinePoint (x : PrismPoint N l) : Prop :=
  x = P ∨ x = A ∨ x = X1 ∨ (∃ i, x = rung i) ∨ (∃ c, x = base c) ∨ ∃ q k, x = power q k

theorem isLinePoint_ofParam (q : PrismParam N) : IsLinePoint (ofParam q : PrismPoint N l) := by
  cases q with
  | inl i => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  | inr c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))

theorem isLinePoint_chainOut (q : PrismParam N) (k : Fin (chainKinds l).length) :
    IsLinePoint (chainOut q k : PrismPoint N l) := by
  unfold chainOut
  split_ifs
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem isLinePoint_chainIn₁ (q : PrismParam N) (k : Fin (chainKinds l).length) :
    IsLinePoint (chainIn₁ q k : PrismPoint N l) := by
  unfold chainIn₁
  split_ifs
  · exact isLinePoint_ofParam q
  · exact isLinePoint_chainOut q _

theorem isLinePoint_chainIn₂ (q : PrismParam N) (k : Fin (chainKinds l).length) :
    IsLinePoint (chainIn₂ q k : PrismPoint N l) := by
  unfold chainIn₂
  split_ifs
  · exact isLinePoint_ofParam q
  · exact isLinePoint_chainIn₁ q k

theorem lineThrough_gate_left {x : PrismPoint N l} (hx : IsLinePoint x) (q : PrismParam N)
    (k : Fin (chainKinds l).length) (g : Fin 5) :
    lineThrough x (gate q k g) = gateLine q k g x := by
  rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨q', k', rfl⟩ <;>
    simp [lineThrough, lineThrough₀]

theorem lineThrough_gate_right {x : PrismPoint N l} (hx : IsLinePoint x) (q : PrismParam N)
    (k : Fin (chainKinds l).length) (g : Fin 5) :
    lineThrough (gate q k g) x = gateLine q k g x := by
  rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨q', k', rfl⟩ <;>
    simp [lineThrough, lineThrough₀]

theorem lineThrough_xVertex (c : Fin 2) (i j : Fin (prismSize N)) (hj : j = prismPrev i ∨ j = i) :
    lineThrough (xVertex c i : PrismPoint N l) (edge c j) = some (.vertex c i) ∧
      lineThrough (edge c j) (xVertex c i : PrismPoint N l) = some (.vertex c i) := by
  unfold xVertex
  by_cases hm : IsMissing N i
  · have hp := not_isMissing_prismPrev hm
    fin_cases c <;> rcases hj with rfl | rfl <;>
      simp [hm, hp, lineThrough, lineThrough₀, vertexThrough, prismNext_prismPrev]
  · rcases hj with rfl | rfl <;> simp [hm, lineThrough, lineThrough₀]

theorem lineThrough_edge_prev (c : Fin 2) (i : Fin (prismSize N)) :
    lineThrough (edge c (prismPrev i) : PrismPoint N l) (edge c i) = some (.vertex c i) ∧
      lineThrough (edge c i : PrismPoint N l) (edge c (prismPrev i)) = some (.vertex c i) := by
  have h₁ := prismNext_prismPrev i
  have h₂ := (prismNext_ne_prismPrev i).symm
  simp [lineThrough, lineThrough₀, h₁, h₂]

theorem lineThrough_eq_some {L : PrismLine N l} {a b : PrismPoint N l} (hab : a ≠ b)
    (ha : L.Mem a) (hb : L.Mem b) : lineThrough a b = some L := by
  cases L with
  | X => cases a <;> cases b <;> simp_all [PrismLine.Mem, lineThrough, lineThrough₀]
  | Y => cases a <;> cases b <;>
      simp_all [PrismLine.Mem, lineThrough, lineThrough₀, ne_prismNext_of_parity]
  | Z => cases a <;> cases b <;>
      simp_all [PrismLine.Mem, lineThrough, lineThrough₀, ne_prismNext_of_parity]
  | AB => cases a <;> cases b <;> simp_all [PrismLine.Mem, lineThrough, lineThrough₀]
  | vertex c i =>
    simp only [PrismLine.Mem] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact (lineThrough_xVertex c i _ (Or.inl rfl)).1
    · exact (lineThrough_xVertex c i _ (Or.inr rfl)).1
    · exact (lineThrough_xVertex c i _ (Or.inl rfl)).2
    · exact absurd rfl hab
    · exact (lineThrough_edge_prev c i).1
    · exact (lineThrough_xVertex c i _ (Or.inr rfl)).2
    · exact (lineThrough_edge_prev c i).2
    · exact absurd rfl hab
  | transfer c =>
    simp only [PrismLine.Mem] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [lineThrough, lineThrough₀, prismZero]
  | gateU q k =>
    simp only [PrismLine.Mem] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [lineThrough, lineThrough₀, gatePair, gateLine]
  | gateV q k =>
    simp only [PrismLine.Mem] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [lineThrough, lineThrough₀, gatePair, gateLine]
  | gate1 q k =>
    simp only [PrismLine.Mem] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [lineThrough, lineThrough₀, gatePair, gateLine]
  | gateX q k =>
    simp only [PrismLine.Mem] at ha hb
    have hx := isLinePoint_chainIn₁ (l := l) q k
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (rw [lineThrough_gate_left hx]; simp [gateLine])
      | (rw [lineThrough_gate_right hx]; simp [gateLine])
      | simp [lineThrough, lineThrough₀, gatePair]
  | gateY q k =>
    simp only [PrismLine.Mem] at ha hb
    have hx := isLinePoint_chainIn₂ (l := l) q k
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (rw [lineThrough_gate_left hx]; simp [gateLine])
      | (rw [lineThrough_gate_right hx]; simp [gateLine])
      | simp [lineThrough, lineThrough₀, gatePair]
  | gateZ q k =>
    simp only [PrismLine.Mem] at ha hb
    have hx := isLinePoint_chainOut (l := l) q k
    have h₁ := (chainIn₁_ne_chainOut (l := l) q k).symm
    have h₂ := (chainIn₂_ne_chainOut (l := l) q k).symm
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (rw [lineThrough_gate_left hx]; simp [gateLine, h₁, h₂])
      | (rw [lineThrough_gate_right hx]; simp [gateLine, h₁, h₂])
      | simp [lineThrough, lineThrough₀, gatePair]

end PrismPoint

def prismLines (N l : ℕ) : Set (Set (PrismPoint N l)) :=
  Set.range fun L : PrismLine N l => {p | L.Mem p}

theorem isPartialLinearSpace_prismLines (N l : ℕ) : IsPartialLinearSpace (prismLines N l) := by
  rintro _ ⟨L, rfl⟩ _ ⟨L', rfl⟩ a b hab ha hb ha' hb'
  have h₁ := PrismPoint.lineThrough_eq_some hab ha hb
  have h₂ := PrismPoint.lineThrough_eq_some hab ha' hb'
  rw [h₁] at h₂
  cases h₂
  rfl

def prismMatroid (N l : ℕ) : Matroid (PrismPoint N l) :=
  matroidOfLines (prismLines N l) (isPartialLinearSpace_prismLines N l)

variable {N l : ℕ}

theorem prismLines_exists_triple :
    ∃ T : Set (PrismPoint N l), T.ncard = 3 ∧ ∀ ℓ ∈ prismLines N l, ¬ T ⊆ ℓ := by
  refine ⟨{.P, .A, .B}, Set.ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩, ?_⟩
  rintro _ ⟨L, rfl⟩ h
  have hP : L.Mem .P := h (by simp)
  have hA : L.Mem .A := h (by simp)
  have hB : L.Mem .B := h (by simp)
  have := PrismPoint.lineThrough_eq_some (by simp) hP hA
  simp only [PrismPoint.lineThrough, PrismPoint.lineThrough₀, Option.some_or,
    Option.some.injEq] at this
  subst this
  exact hB

theorem prismMatroid_ground : (prismMatroid N l).E = Set.univ := rfl

theorem isSimpleRankThree_prismMatroid : IsSimpleRankThree (prismMatroid N l) :=
  isSimpleRankThree_matroidOfLines prismLines_exists_triple

theorem prismMatroid_isBase_iff {a b c : PrismPoint N l} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (prismMatroid N l).IsBase ↑({a, b, c} : Finset (PrismPoint N l)) ↔
      ∀ L : PrismLine N l, ¬ (L.Mem a ∧ L.Mem b ∧ L.Mem c) := by
  rw [prismMatroid, isBase_matroidOfLines_iff prismLines_exists_triple]
  have h3 : ({a, b, c} : Set (PrismPoint N l)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, h3, true_and, prismLines, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, Set.insert_subset_iff,
    Set.singleton_subset_iff, Set.mem_ofPred_eq]

theorem prismMatroid_isBase_of_lineThrough {a b c : PrismPoint N l} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : ∀ L, PrismPoint.lineThrough a b = some L → ¬ L.Mem c) :
    (prismMatroid N l).IsBase ↑({a, b, c} : Finset (PrismPoint N l)) := by
  rw [prismMatroid_isBase_iff hab hac hbc]
  rintro L ⟨ha, hb, hc⟩
  exact h L (PrismPoint.lineThrough_eq_some hab ha hb) hc

theorem prismMatroid_not_isBase {a b c : PrismPoint N l} (L : PrismLine N l) (ha : L.Mem a)
    (hb : L.Mem b) (hc : L.Mem c) :
    ¬ (prismMatroid N l).IsBase ↑({a, b, c} : Finset (PrismPoint N l)) := by
  intro hB
  rw [prismMatroid, isBase_matroidOfLines_iff prismLines_exists_triple] at hB
  refine hB.2 _ ⟨L, rfl⟩ ?_
  intro x hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

end B0178
