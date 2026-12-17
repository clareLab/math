module

public import Mathlib.Computability.Encoding
public import B0013.Defs

@[expose] public section

namespace B0013.Bits

open Computability Statements

variable {α β : Type}

def many (get : Word → Option (α × Word)) : Nat → Word → Option (List α × Word)
  | 0, _ | _, [] => none
  | _ + 1, false :: w => some ([], w)
  | n + 1, true :: w => do
    let (a, v) ← get w
    let (as, u) ← many get n v
    return (a :: as, u)

private theorem many_frame {get : Word → Option (α × Word)} {put : α → Word}
    (h : ∀ a w, get (put a ++ w) = some (a, w)) (xs : List α) (w : Word)
    (n : Nat) (hn : (frame put xs).length ≤ n) :
    many get n (frame put xs ++ w) = some (xs, w) := by
  induction xs generalizing n with
  | nil => cases n <;> simp_all [many, frame]
  | cons a xs ih =>
    simp only [frame, List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ n => simp [frame, many, h, ih n (by omega)]

inductive Format : Type → Type 1
  | bit : Format Bool
  | nat : Format Nat
  | pair {α β : Type} : Format α → Format β → Format (α × β)
  | seq {α : Type} : Format α → Format (List α)

def Format.put {α : Type} : Format α → α → Word
  | .bit, b => [b]
  | .nat, n => frame (fun b => [b]) (encodeNat n)
  | .pair a b, x => a.put x.1 ++ b.put x.2
  | .seq a, xs => frame a.put xs

def getBit : Word → Option (Bool × Word)
  | [] => none
  | b :: w => some (b, w)

def Format.get {α : Type} : Format α → Word → Option (α × Word)
  | .bit, w => getBit w
  | .nat, w => (many getBit w.length w).map fun (ds, v) => (decodeNat ds, v)
  | .pair a b, w => do
    let (x, v) ← a.get w
    let (y, u) ← b.get v
    return ((x, y), u)
  | .seq a, w => many a.get w.length w

theorem Format.get_put (s : Format α) (x : α) (w : Word) :
    s.get (s.put x ++ w) = some (x, w) := by
  induction s generalizing w with
  | bit => rfl
  | nat =>
    have h : ∀ b v, getBit ([b] ++ v) = some (b, v) := by intros; rfl
    simp only [get, put, List.length_append, many_frame h _ _ _ (Nat.le_add_right _ _)]
    simp
  | pair a b ha hb => simp [get, put, ha, hb]
  | seq a ha =>
    simp only [get, put, List.length_append]
    exact many_frame ha _ _ _ (Nat.le_add_right _ _)

class Binary (α : Type) where
  format : Format α

instance : Binary Bool := ⟨.bit⟩
instance : Binary Nat := ⟨.nat⟩
instance [Binary α] [Binary β] : Binary (α × β) := ⟨.pair Binary.format Binary.format⟩
instance [Binary α] : Binary (List α) := ⟨.seq Binary.format⟩

variable [Binary α] [Binary β]

def encode (x : α) : Word := Binary.format.put x

def decode (w : Word) : Option α := do
  let (x, _) ← (Binary.format (α := α)).get w
  if encode x = w then some x else none

@[simp] theorem decode_encode (x : α) : decode (encode x) = some x := by
  have h := (Binary.format (α := α)).get_put x []
  rw [List.append_nil] at h
  simp [decode, encode, h]

theorem decode_eq_some {x : α} {w : Word} : decode w = some x ↔ encode x = w := by
  refine ⟨?_, fun h => h ▸ decode_encode x⟩
  unfold decode
  cases h : (Binary.format (α := α)).get w with
  | none => simp
  | some p =>
    by_cases e : encode p.1 = w
    · simp [e]; intro he; exact he ▸ e
    · simp [e]

def encoding (α : Type) [Binary α] : Encoding α Bool :=
  ⟨encode, decode, decode_encode⟩

theorem encode_injective : Function.Injective (encode (α := α)) :=
  (encoding α).encode_injective

def width (x : α) := (encode x).length

@[simp] theorem width_bit (b : Bool) : width b = 1 := rfl
@[simp] theorem width_nil : width ([] : List α) = 1 := rfl
@[simp] theorem width_cons (a : α) (xs : List α) :
    width (a :: xs) = width a + width xs + 1 := by
  change (true :: (encode a ++ encode xs)).length = _
  rw [List.length_cons, List.length_append]
  rfl

@[simp] theorem width_pair (x : α × β) : width x = width x.1 + width x.2 :=
  by change (encode x.1 ++ encode x.2).length = _; exact List.length_append

theorem length_le_width (xs : List α) : xs.length ≤ width xs := by
  induction xs <;> simp; omega

theorem width_append (xs ys : List α) :
    width (xs ++ ys) + 1 = width xs + width ys := by
  induction xs <;> simp <;> omega

@[simp] theorem width_word (w : Word) : width w = 2 * w.length + 1 := by
  induction w <;> simp; omega

private theorem digits_length (n : Nat) : (encodeNat n).length = n.size := by
  have hp (p : PosNum) : (encodePosNum p).length = p.natSize := by
    induction p <;> simp_all [encodePosNum, PosNum.natSize]
  have hn (m : Num) : (encodeNum m).length = m.natSize := by
    cases m with
    | zero => rfl
    | pos p => exact hp p
  rw [encodeNat, hn, Num.natSize_to_nat, Num.to_of_nat]

@[simp] theorem width_nat (n : Nat) : width n = 2 * n.size + 1 := by
  change width (encodeNat n) = _
  rw [width_word, digits_length]

end B0013.Bits
