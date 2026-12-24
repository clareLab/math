module

@[expose] public section

namespace B0100

def ofDigitsPow (l : List Nat) : Nat := l.foldr (fun c n => c + (n <<< 376)) 0

def entry (table width i : Nat) : Nat := (table >>> (width * i)) % (2 ^ width)

noncomputable def allBelow (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k r => f k && r) n

noncomputable def sumBelow (f : Nat → Int) (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun k r => r + f k) n

def matCode (a b c d : Nat) : Nat := a + 29 * b + 841 * c + 24389 * d

def mulCode (p q : Nat) : Nat :=
  matCode ((p % 29 * (q % 29) + p / 29 % 29 * (q / 841 % 29)) % 29)
    ((p % 29 * (q / 29 % 29) + p / 29 % 29 * (q / 24389 % 29)) % 29)
    ((p / 841 % 29 * (q % 29) + p / 24389 % 29 * (q / 841 % 29)) % 29)
    ((p / 841 % 29 * (q / 29 % 29) + p / 24389 % 29 * (q / 24389 % 29)) % 29)

def invCode (p : Nat) : Nat :=
  matCode (p / 24389 % 29) ((29 - p / 29 % 29) % 29) ((29 - p / 841 % 29) % 29) (p % 29)

def diagAutCode (p : Nat) : Nat :=
  matCode (p % 29) (2 * (p / 29 % 29) % 29) (15 * (p / 841 % 29) % 29) (p / 24389 % 29)

def diagAutInvCode (p : Nat) : Nat :=
  matCode (p % 29) (15 * (p / 29 % 29) % 29) (2 * (p / 841 % 29) % 29) (p / 24389 % 29)

def codeValid (c : Nat) : Bool :=
  Nat.blt c 707281 &&
    Nat.beq ((c % 29 * (c / 24389) + 841 - c / 29 % 29 * (c / 841 % 29)) % 29) 1

def conjCode (g c : Nat) : Nat := mulCode (mulCode g c) (invCode g)

def commCode (a b : Nat) : Nat := mulCode (mulCode a b) (mulCode (invCode a) (invCode b))

end B0100
