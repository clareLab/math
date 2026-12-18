module

public import B0016.Defs.Reduction

@[expose] public section

namespace B0016

open B0016.Statements

def pivotOf (r : Word) (base d n : ℕ) : Fin n → Bits d :=
  fun l k => bitAt r (base + l.val * d + k.val)

end B0016
