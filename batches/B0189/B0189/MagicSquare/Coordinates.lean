module

public import B0189.MagicSquare.Relations

@[expose] public section

namespace B0189.MagicSquare

variable {R : Type} [Ring R] {p q : Fin 3 → Outcome → R} {L : R}

def firstPair (r : Outcome → R) : R := r (false, false) + r (false, true)

def secondPair (r : Outcome → R) : R := r (false, false) + r (true, false)

theorem part_pair (r : Outcome → R) :
    part r (fun x => !x.1) = firstPair r ∧ part r (fun x => !x.2) = secondPair r := by
  have hu : (Finset.univ : Finset Outcome) =
      {(false, false), (false, true), (true, false), (true, true)} := by decide
  simp [part, firstPair, secondPair, hu]

namespace IsContext

variable {r : Outcome → R}

theorem firstPair_sign (h : IsContext r L) :
    sign r Prod.snd * firstPair r = r (false, false) - r (false, true) := by
  simp [firstPair, sign, two_mul, sub_mul, add_mul, mul_add, h.part_mul]
  abel

theorem secondPair_sign (h : IsContext r L) :
    sign r Prod.fst * secondPair r = r (false, false) - r (true, false) := by
  simp [secondPair, sign, two_mul, sub_mul, add_mul, mul_add, h.part_mul]
  abel

theorem commute_firstPair (h : IsContext r L) :
    sign r Prod.snd * firstPair r = firstPair r * sign r Prod.snd := by
  rw [← (part_pair r).1, sign, two_mul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
  rw [h.part_mul_part, h.part_mul_part]
  simp only [Bool.and_comm]

end IsContext

namespace IsSquare

theorem pair_eq (h : IsSquare p q L) : secondPair (p 0) = firstPair (q 1) := by
  rw [← (part_pair _).2, ← (part_pair _).1]
  apply (h.row 0).part_eq (h.col 1)
  intro x y he
  apply h.conflict
  change x.2 ≠ y.1
  exact fun e => he (congrArg Bool.not e)

theorem middle_eq (h : IsSquare p q L) :
    sign (p 1) Prod.snd = sign (q 1) Prod.snd := h.agree 1 1

theorem commute_pair (h : IsSquare p q L) :
    sign (p 1) Prod.snd * secondPair (p 0) = secondPair (p 0) * sign (p 1) Prod.snd := by
  rw [h.pair_eq, h.middle_eq, (h.col 1).commute_firstPair]

theorem joint (h : IsSquare p q L) :
    q 1 (false, false) + q 1 (false, false) =
    secondPair (p 0) + sign (p 1) Prod.snd * secondPair (p 0) := by
  rw [h.pair_eq, h.middle_eq, (h.col 1).firstPair_sign, firstPair]
  abel

theorem restricted_relation (h : IsSquare p q L) :
    let E := sign (p 1) Prod.snd
    let P := p 0 (false, false)
    let Q := p 0 (true, false)
    (P - Q) * E = -(E * (P - Q)) := by
  dsimp only
  have he := congrArg (fun x => x * secondPair (p 0)) h.central_relation
  rw [mul_assoc, h.commute_pair, ← mul_assoc, (h.row 0).secondPair_sign,
    mul_assoc (1 - 2 * L), mul_assoc, (h.row 0).secondPair_sign,
    sub_mul 1, one_mul, two_mul, add_mul, ← mul_assoc L, (h.row 1).sign_total,
    mul_assoc _ L, mul_sub L, (h.row 0).total_mul, (h.row 0).total_mul] at he
  rw [he]
  abel

theorem interchange [Algebra ℂ R] (h : IsSquare p q L) :
    let E := sign (p 1) Prod.snd
    let P := p 0 (false, false)
    let Q := p 0 (true, false)
    E * P * E = Q ∧ E * Q * E = P := by
  dsimp only
  have he := h.restricted_relation
  have hc := h.commute_pair
  dsimp only [secondPair] at he hc
  rw [sub_mul, mul_sub] at he
  rw [mul_add, add_mul] at hc
  have hp : sign (p 1) Prod.snd * p 0 (false, false) =
      p 0 (true, false) * sign (p 1) Prod.snd := by
    apply eq_of_add_self_eq
    calc
      _ = sign (p 1) Prod.snd * p 0 (false, false) +
          sign (p 1) Prod.snd * p 0 (true, false) -
          -(sign (p 1) Prod.snd * p 0 (false, false) -
            sign (p 1) Prod.snd * p 0 (true, false)) := by abel
      _ = _ := by rw [hc, ← he]; abel
  have hs := (h.row 1).sign_sq Prod.snd
  have ha := congrArg (fun x => x * sign (p 1) Prod.snd) hp
  have hb := congrArg (fun x => sign (p 1) Prod.snd * x) hp
  rw [mul_assoc (p 0 _), hs, mul_one] at ha
  rw [← mul_assoc, hs, one_mul, ← mul_assoc] at hb
  exact ⟨ha, hb.symm⟩

end IsSquare

end B0189.MagicSquare
