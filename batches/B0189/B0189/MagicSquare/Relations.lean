module

public import B0189.MagicSquare.Context

@[expose] public section

namespace B0189.MagicSquare

variable {R : Type} [Ring R]

def parity (i : Outcome) : Bool := xor i.1 i.2

def rowBit (j : Fin 3) : Outcome → Bool :=
  if j = 0 then Prod.fst else if j = 1 then Prod.snd else parity

def columnBit (i j : Fin 3) : Outcome → Bool :=
  if i = 2 ∧ j = 2 then fun x => !(parity x) else rowBit i

structure IsSquare (p q : Fin 3 → Outcome → R) (L : R) : Prop where
  row : ∀ i, IsContext (p i) L
  col : ∀ j, IsContext (q j) L
  conflict : ∀ i j x y, rowBit j x ≠ columnBit i j y → p i x * q j y = 0

variable {p q : Fin 3 → Outcome → R} {L : R}

theorem IsContext.sign_product {r : Outcome → R} (h : IsContext r L) :
    sign r parity = sign r Prod.fst * sign r Prod.snd := (h.sign_mul _ _).symm

theorem IsContext.sign_product_rev {r : Outcome → R} (h : IsContext r L) :
    sign r parity = sign r Prod.snd * sign r Prod.fst := by
  rw [h.sign_mul]
  have he : parity = fun i : Outcome => xor i.2 i.1 := by
    funext i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  rw [he]

namespace IsSquare

theorem agree (h : IsSquare p q L) (i j : Fin 3) :
    sign (p i) (rowBit j) = sign (q j) (columnBit i j) := by
  rw [sign, sign, (h.row i).part_eq (h.col j) (h.conflict i j)]

theorem first (h : IsSquare p q L) (j : Fin 3) :
    sign (q j) Prod.fst = sign (p 0) (rowBit j) := (h.agree 0 j).symm

theorem second (h : IsSquare p q L) (j : Fin 3) :
    sign (q j) Prod.snd = sign (p 1) (rowBit j) := (h.agree 1 j).symm

theorem central_relation (h : IsSquare p q L) :
    sign (p 0) Prod.fst * sign (p 1) Prod.snd =
      (1 - 2 * L) * (sign (p 1) Prod.snd * sign (p 0) Prod.fst) := by
  have ha : sign (p 2) Prod.fst = sign (q 0) parity := h.agree 2 0
  have hb : sign (p 2) Prod.snd = sign (q 1) parity := h.agree 2 1
  have hc : sign (p 2) parity = sign (q 2) (fun x => !(parity x)) := h.agree 2 2
  rw [(h.row 2).sign_product, ha, hb, (h.col 2).sign_neg,
    (h.col 0).sign_product_rev, (h.col 1).sign_product_rev,
    (h.col 2).sign_product_rev, h.first, h.first, h.first,
    h.second, h.second, h.second] at hc
  change sign (p 1) Prod.fst * sign (p 0) Prod.fst *
      (sign (p 1) Prod.snd * sign (p 0) Prod.snd) =
    (1 - 2 * L) * (sign (p 1) parity * sign (p 0) parity) at hc
  rw [(h.row 1).sign_product, (h.row 0).sign_product] at hc
  have hj : (1 - 2 * L) * (1 - 2 * L) = 1 := by
    have e : sign (p 0) (fun _ => true) = 1 - 2 * L := by
      simp [sign, part, (h.row 0).total]
    rw [← e, (h.row 0).sign_sq]
  have hd : (1 - 2 * L) * sign (p 1) Prod.fst = sign (p 1) Prod.fst * (1 - 2 * L) := by
    rw [two_mul, sub_mul, mul_sub, add_mul, mul_add, (h.row 1).sign_total, one_mul, mul_one]
  have he := congrArg (fun x => (1 - 2 * L) * x) hc
  rw [← mul_assoc (1 - 2 * L) (1 - 2 * L), hj, one_mul] at he
  exact magicSquare_commutation rfl rfl rfl rfl rfl he.symm hd hj
    ((h.row 1).sign_sq _) ((h.row 0).sign_sq _)

end IsSquare

end B0189.MagicSquare
