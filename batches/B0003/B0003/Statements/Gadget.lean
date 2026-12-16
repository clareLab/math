import B0003.Statements.Basic

namespace B0003.Statements

def neg (l : Lit) : Lit := (l.1, !l.2)

def majC (z : ℕ) (u v w : Lit) : CNF :=
  [[neg u, neg v, (z, true)], [u, v, (z, false)],
   [neg u, neg w, (z, true)], [u, w, (z, false)],
   [neg v, neg w, (z, true)], [v, w, (z, false)]]

def xorC (a b t : ℕ) : CNF :=
  [[(a, true), (b, true), (t, false)], [(a, true), (b, false), (t, true)],
   [(a, false), (b, true), (t, true)], [(a, false), (b, false), (t, false)]]

def eqC (u v w : ℕ) : CNF :=
  [[(u, false), (v, true), (w, true)], [(u, false), (v, true), (w, false)],
   [(u, true), (v, false), (w, true)], [(u, true), (v, false), (w, false)]]

def clauseC (o n j : ℕ) : Clause → CNF
  | [l₀, l₁, l₂] =>
    majC (o + 1 + n + j) (o + 1 + l₀.1, l₀.2) (o + 1 + l₁.1, l₁.2) (o, false) ++
      [[(o + 1 + n + j, true), (o + 1 + l₂.1, l₂.2), (o, true)],
       [(o + 1 + n + j, false), (o + 1 + l₂.1, !l₂.2), (o, false)]]
  | _ => []

def termC (o n m t : ℕ) (s : Fin n → Bool) (i : ℕ) : CNF :=
  eqC (o + 1 + n + m + i) (if ext s i then o + 1 + i else o) t

def accIdx (o n m i : ℕ) : ℕ := if i = 0 then o + 1 + n + m else o + 2 * n + m + 3 * i

def stepC (o n m i : ℕ) : CNF :=
  majC (o + 1 + 2 * n + m + 3 * i) (accIdx o n m i, true) (o + 2 + n + m + i, true) (o, false) ++
  majC (o + 2 + 2 * n + m + 3 * i) (accIdx o n m i, true) (o + 2 + n + m + i, true) (o, true) ++
  majC (o + 3 + 2 * n + m + 3 * i) (o + 1 + 2 * n + m + 3 * i, true)
    (o + 2 + 2 * n + m + 3 * i, false) (o, true)

def sideC (n : ℕ) (F : CNF) (s : Fin n → Bool) (o t : ℕ) : CNF :=
  (List.range F.length).flatMap (fun j => clauseC o n j (F.getD j [])) ++
  (List.range n).flatMap (termC o n F.length t s) ++
  (List.range (n - 1)).flatMap (stepC o n F.length)

def side (n m : ℕ) : ℕ := 1 + n + m + n + 3 * (n - 1)

def gadgetSize (n m : ℕ) : ℕ := 2 * side n m + 1

def gadget (n : ℕ) (F : CNF) (p q : Fin n → Bool) : CNF :=
  sideC n F q 0 (2 * side n F.length) ++
  sideC n F p (side n F.length) (2 * side n F.length) ++
  xorC 0 (side n F.length) (2 * side n F.length) ++
  (List.range n).flatMap (fun i => xorC (1 + i) (side n F.length + 1 + i) (2 * side n F.length)) ++
  eqC (accIdx 0 n F.length (n - 1)) (2 * side n F.length) (side n F.length) ++
  eqC (accIdx (side n F.length) n F.length (n - 1)) (2 * side n F.length) 0

def orTwo (a : ℕ → Bool) : Clause → Bool
  | l₀ :: l₁ :: _ => litVal a l₀ || litVal a l₁
  | _ => false

def sideVal (n : ℕ) (F : CNF) (s x : Fin n → Bool) (k : ℕ) : Bool :=
  if k = 0 then false
  else if k < 1 + n then ext x (k - 1)
  else if k < 1 + n + F.length then orTwo (ext x) (F.getD (k - 1 - n) [])
  else if k < 1 + 2 * n + F.length then ext s (k - 1 - n - F.length) && ext x (k - 1 - n - F.length)
  else if (k - (1 + 2 * n + F.length)) % 3 = 0 then
    pre s x ((k - (1 + 2 * n + F.length)) / 3 + 1) ||
      (ext s ((k - (1 + 2 * n + F.length)) / 3 + 1) && ext x ((k - (1 + 2 * n + F.length)) / 3 + 1))
  else if (k - (1 + 2 * n + F.length)) % 3 = 1 then
    pre s x ((k - (1 + 2 * n + F.length)) / 3 + 1) &&
      (ext s ((k - (1 + 2 * n + F.length)) / 3 + 1) && ext x ((k - (1 + 2 * n + F.length)) / 3 + 1))
  else pre s x ((k - (1 + 2 * n + F.length)) / 3 + 2)

def liftN (n : ℕ) (F : CNF) (p q x : Fin n → Bool) (k : ℕ) : Bool :=
  if k < side n F.length then sideVal n F q x k ^^ dot p x
  else if k < 2 * side n F.length then sideVal n F p x (k - side n F.length) ^^ dot q x
  else if k = 2 * side n F.length then dot p x ^^ dot q x
  else false

def lift (n : ℕ) (F : CNF) (p q x : Fin n → Bool) : Fin (gadgetSize n F.length) → Bool :=
  fun j => liftN n F p q x j.val

def CrossGadget : Prop :=
  ∀ (n : ℕ) (F : CNF) (p q : Fin n → Bool), 1 ≤ n → Exact3 n F →
    gadgetSize n F.length = 10 * n + 2 * F.length - 3 ∧
    gadgetSize n F.length % 2 = 1 ∧
    Exact3 (gadgetSize n F.length) (gadget n F p q) ∧
    (gadget n F p q).length = 48 * n + 16 * F.length - 24 ∧
    (∀ x : Fin n → Bool, Solution n F x →
      Solution (gadgetSize n F.length) (gadget n F p q) (lift n F p q x)) ∧
    (∀ z : Fin (gadgetSize n F.length) → Bool, Solution (gadgetSize n F.length) (gadget n F p q) z →
      ∃ x : Fin n → Bool, Solution n F x ∧ z = lift n F p q x) ∧
    (∀ (x : Fin n → Bool) (i : Fin n),
      (ext (lift n F p q x) (1 + i.val) ^^ ext (lift n F p q x) 0) = x i) ∧
    (∀ (x : Fin n → Bool) (j : Fin (gadgetSize n F.length)),
      (j.val < side n F.length ∨ j.val = 2 * side n F.length) →
        lift n F p q x j = (dot p x ^^ lift n F (fun _ => false) q x j)) ∧
    (∀ (x : Fin n → Bool) (j : Fin (gadgetSize n F.length)),
      side n F.length ≤ j.val → j.val < 2 * side n F.length →
        lift n F p q x j = (dot q x ^^ lift n F p (fun _ => false) x j)) ∧
    (∀ (x : Fin n → Bool) (j : Fin (gadgetSize n F.length)),
      j.val = 2 * side n F.length → lift n F p q x j = (dot p x ^^ dot q x))

end B0003.Statements
