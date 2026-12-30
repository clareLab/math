module

public import B0192.Rational.Evaluation
public import B0192.Rational.NatOrdinal

@[expose] public section

namespace B0192

noncomputable section

open NatOrdinal

@[instance_reducible]
def natOrdinalRationalSemiring (U : Type*) [Group U] : RationalSemiring U NatOrdinal where
  left_distrib := mul_add
  right_distrib := add_mul
  unitHom := 1
  star x := omegaPow (omegaPow x)
  star_unit_mul_unit u v r := by simp only [MonoidHom.one_apply, mul_one, one_mul]

variable {U : Type*} [Group U]

def RationalTerm.tree (t : RationalTerm U) : NatOrdinal :=
  letI := natOrdinalRationalSemiring U
  t.eval

def RationalMonomial.tree (m : RationalMonomial U) : NatOrdinal :=
  letI := natOrdinalRationalSemiring U
  m.eval

def RationalMonomial.exponent : RationalMonomial U → NatOrdinal
  | .unit _ => 0
  | .atom f m => omegaPow f.tree + m.exponent

namespace RationalMonomial

theorem tree_unit (u : U) : (RationalMonomial.unit u).tree = 1 :=
  rfl

theorem tree_atom (f : RationalTerm U) (m : RationalMonomial U) :
    (RationalMonomial.atom f m).tree = omegaPow (omegaPow f.tree) * m.tree :=
  rfl

theorem tree_eq_omegaPow : ∀ m : RationalMonomial U, m.tree = omegaPow m.exponent
  | .unit _ => omegaPow_zero.symm
  | .atom f m => by
    rw [tree_atom, tree_eq_omegaPow m, exponent, omegaPow_add]

theorem tree_ne_zero (m : RationalMonomial U) : m.tree ≠ 0 := by
  rw [tree_eq_omegaPow]
  intro h
  have h' := congrArg log h
  rw [log_omegaPow, log_zero] at h'
  exact WithBot.coe_ne_bot h'

theorem tree_mulLeft (u : U) (m : RationalMonomial U) : (m.mulLeft u).tree = m.tree := by
  let _ := natOrdinalRationalSemiring U
  change (m.mulLeft u).eval = m.eval
  rw [eval_mulLeft]
  exact one_mul _

theorem tree_mulRight (v : U) (m : RationalMonomial U) : (m.mulRight v).tree = m.tree := by
  let _ := natOrdinalRationalSemiring U
  change (m.mulRight v).eval = m.eval
  rw [eval_mulRight]
  exact mul_one _

theorem tree_mul (m m' : RationalMonomial U) : (m.mul m').tree = m.tree * m'.tree := by
  let _ := natOrdinalRationalSemiring U
  exact eval_mul m m'

end RationalMonomial

namespace RationalTerm

theorem tree_mono (m : RationalMonomial U) : (RationalTerm.mono m).tree = m.tree :=
  rfl

theorem tree_add (m : RationalMonomial U) (t : RationalTerm U) :
    (RationalTerm.add m t).tree = m.tree + t.tree :=
  rfl

theorem tree_append (t t' : RationalTerm U) : (t.append t').tree = t.tree + t'.tree := by
  let _ := natOrdinalRationalSemiring U
  exact eval_append t t'

theorem tree_mul (t t' : RationalTerm U) : (t.mul t').tree = t.tree * t'.tree := by
  let _ := natOrdinalRationalSemiring U
  exact eval_mul t t'

theorem tree_star (t : RationalTerm U) : t.star.tree = omegaPow (omegaPow t.tree) := by
  let _ := natOrdinalRationalSemiring U
  exact eval_star t

theorem tree_ofUnit (u : U) : (ofUnit u).tree = 1 :=
  rfl

theorem tree_mulLeft (u : U) (t : RationalTerm U) : (t.mulLeft u).tree = t.tree := by
  let _ := natOrdinalRationalSemiring U
  change (t.mulLeft u).eval = t.eval
  rw [eval_mulLeft]
  exact one_mul _

theorem tree_mulRight (v : U) (t : RationalTerm U) : (t.mulRight v).tree = t.tree := by
  let _ := natOrdinalRationalSemiring U
  change (t.mulRight v).eval = t.eval
  rw [eval_mulRight]
  exact mul_one _

theorem tree_eq_of_equiv {t t' : RationalTerm U} (h : Equiv t t') : t.tree = t'.tree := by
  let _ := natOrdinalRationalSemiring U
  exact eval_eq_of_equiv h

theorem tree_ne_zero : ∀ t : RationalTerm U, t.tree ≠ 0
  | .mono m => m.tree_ne_zero
  | .add m t => fun h => m.tree_ne_zero (le_antisymm (by
      have h' := self_le_add m.tree t.tree
      rwa [← tree_add, h] at h') (NatOrdinal.zero_le _))

end RationalTerm

mutual

theorem RationalTerm.tree_lt_epsilonZero : ∀ t : RationalTerm U, t.tree < epsilonZero
  | .mono m => RationalMonomial.tree_lt_epsilonZero m
  | .add m t => add_lt_epsilonZero (RationalMonomial.tree_lt_epsilonZero m)
      (RationalTerm.tree_lt_epsilonZero t)

theorem RationalMonomial.tree_lt_epsilonZero : ∀ m : RationalMonomial U, m.tree < epsilonZero
  | .unit _ => one_lt_epsilonZero
  | .atom f m => mul_lt_epsilonZero
      (omegaPow_lt_epsilonZero (omegaPow_lt_epsilonZero (RationalTerm.tree_lt_epsilonZero f)))
      (RationalMonomial.tree_lt_epsilonZero m)

end

end

end B0192
