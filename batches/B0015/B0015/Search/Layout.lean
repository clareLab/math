module

public import B0015.Gadgets.OneHot
public import B0015.Search.Numbering
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0015.Search

abbrev Side (d : ℕ) := Fin (2^d)
abbrev Cell (d : ℕ) := Vec d × Vec d
abbrev Tag (d : ℕ) := Vec d × Vec d × Bool
abbrev Table (n d : ℕ) := Tag d → Vec n
abbrev Aux (d : ℕ) :=
  Fin 1 ⊕ Side d ⊕ Side d ⊕ Side d ⊕ Side d ⊕ Cell d ⊕ Cell d
abbrev Var (n d : ℕ) := Fin n ⊕ Aux d

def width (d : ℕ) := 2^d * (2^d * 2)
def size (n d : ℕ) := n + 1 + 4 * 2^d + 2 * (2^d)^2

variable {n d : ℕ}

def tagIndex (d : ℕ) : Tag d ≃ Fin (width d) :=
  ((binary d).prodCongr (((binary d).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finProdFinEquiv

def cellIndex (d : ℕ) : Cell d ≃ Fin (2^d * 2^d) :=
  ((binary d).prodCongr (binary d)).trans finProdFinEquiv

def numbering (n d : ℕ) : Var n d ≃ Fin (size n d) :=
  let cell := cellIndex d
  let e := join (Equiv.refl (Fin n)) (join (Equiv.refl (Fin 1))
    (join (Equiv.refl (Side d)) (join (Equiv.refl (Side d))
    (join (Equiv.refl (Side d)) (join (Equiv.refl (Side d))
    (join cell cell))))))
  e.trans (finCongr (by unfold size; ring))

theorem var_card (n d : ℕ) : Fintype.card (Var n d) = size n d :=
  (Fintype.card_congr (numbering n d)).trans (Fintype.card_fin _)

def src (i : Fin n) : Var n d := .inl i
def polarity : Var n d := .inr (.inl 0)
def uEq (i : Side d) : Var n d := .inr (.inr (.inl i))
def uLe (i : Side d) : Var n d := .inr (.inr (.inr (.inl i)))
def vEq (i : Side d) : Var n d := .inr (.inr (.inr (.inr (.inl i))))
def vLe (i : Side d) : Var n d := .inr (.inr (.inr (.inr (.inr (.inl i)))))
def selector (ij : Cell d) : Var n d := .inr (.inr (.inr (.inr (.inr (.inr (.inl ij))))))
def codeVar (ij : Cell d) : Var n d := .inr (.inr (.inr (.inr (.inr (.inr (.inr ij))))))

def codeBit (t : Tag d) (ij : Cell d) : Bool :=
  t.2.2 ^^ (parity ij.1 t.1 ^^ parity ij.2 t.2.1)

def auxBits (t : Tag d) : Aux d → Bool :=
  let a := binary d t.1
  let b := binary d t.2.1
  let p := t.2.2
  Sum.elim (fun _ => p) <|
  Sum.elim (fun i => p ^^ decide (a = i)) <|
  Sum.elim (fun i => p ^^ decide (a ≤ i)) <|
  Sum.elim (fun i => p ^^ decide (b = i)) <|
  Sum.elim (fun i => p ^^ decide (b ≤ i)) <|
  Sum.elim (fun ij => p ^^ (decide (t.1 = ij.1) && decide (t.2.1 = ij.2))) (codeBit t)

def encode (x : Vec n) (t : Tag d) : Var n d → Bool := Sum.elim x (auxBits t)
def raw (y : Var n d → Bool) : Vec n := fun i => y (src i)

def matchesAt (k : ℕ) (x c : Vec n) : Prop :=
  ∀ i : Fin n, i.val < k → x i = c i

def each {A : Type} {b : ℕ} (e : A ≃ Fin b) : List A := (List.finRange b).map e.symm

@[simp] theorem mem_each {A : Type} {b : ℕ} (e : A ≃ Fin b) (x : A) : x ∈ each e :=
  List.mem_map.mpr ⟨e x, List.mem_finRange _, e.symm_apply_apply _⟩

@[simp] theorem each_length {A : Type} {b : ℕ} (e : A ≃ Fin b) :
    (each e).length = b := by simp [each]

def selects (n d : ℕ) : Formula (Var n d) :=
  oneHot polarity uEq uLe ++ oneHot polarity vEq vLe ++
  (each (cellIndex d)).flatMap fun ij =>
    both polarity (uEq (binary d ij.1)) (vEq (binary d ij.2)) (selector ij)

def guard {ι : Type} (p gate z : ι) (lo hi : Bool) : Formula ι :=
  [[(p,true),(gate,false),(z,lo)], [(p,false),(gate,true),(z,hi)]]

def lines (n d : ℕ) (ij : Cell d) : Formula (Var n d) :=
  (each (cellIndex d)).flatMap fun rs =>
    guard polarity (selector ij) (codeVar rs) (codeBit (ij.1,ij.2,false) rs)
      (codeBit (ij.1,ij.2,true) rs)

def bind (T : Table n d) (k : ℕ) (ij : Cell d) : Formula (Var n d) :=
  ((List.finRange n).filter fun i => decide (i.val < k)).flatMap fun i =>
    guard polarity (selector ij) (src i) (T (ij.1,ij.2,false) i) (T (ij.1,ij.2,true) i)

def zeroCell (d : ℕ) : Cell d := (fun _ => false, fun _ => false)

def padding (n d : ℕ) : Formula (Var n d) :=
  (List.finRange n).map fun i => [(polarity,true), (codeVar (zeroCell d),false), (src i,true)]

def lift (d : ℕ) (F : Formula (Fin n)) : Formula (Var n d) :=
  F.map (List.map fun l => (src l.1,l.2))

def compile (F : Formula (Fin n)) (T : Table n d) (k : ℕ) : Formula (Var n d) :=
  lift d F ++ padding n d ++ selects n d ++
    (each (cellIndex d)).flatMap fun ij => lines n d ij ++ bind T k ij

end B0015.Search
