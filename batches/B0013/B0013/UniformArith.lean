module

public import B0013.UniformNested
public import B0013.WideBits
public import B0013.BitProgram

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

variable {I A : Type} [Binary A] {e : I → A} {x y : I → Nat}

theorem PolyUnaryFrom.congr (p : PolyUnaryFrom e x) (eq : ∀ i, x i = y i) : PolyUnaryFrom e y :=
  funext eq ▸ p

theorem PolyUnaryFrom.div (a : PolyUnaryFrom e x) (b : PolyUnaryFrom e y) (pos : ∀ i, 0 < y i) :
    PolyUnaryFrom e (fun i => x i / y i) := by
  let F (i) := Fin (x i)
  apply PolyUnaryFrom.cutoff a (fun i => Nat.div_le_self ..)
  have j : PolyUnaryFrom (child e F) (fun p => (p.2 : Fin _).val) := counter e F
  refine (((j.add (.const 1)).mul (b.down F)).le (a.down F)).congr ?_
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact (Nat.le_div_iff_mul_le (pos p.1)).symm

theorem PolyUnaryFrom.mod (a : PolyUnaryFrom e x) (b : PolyUnaryFrom e y) (pos : ∀ i, 0 < y i) :
    PolyUnaryFrom e (fun i => x i % y i) := by
  refine (a.sub (b.mul (a.div b pos))).congr ?_
  intro i
  have := Nat.mod_add_div (x i) (y i)
  omega

theorem PolyUnaryFrom.lt (a : PolyUnaryFrom e x) (b : PolyUnaryFrom e y) :
    PolyFrom e (fun i => decide (x i < y i)) := (a.add (.const 1)).le b

theorem PolyUnaryFrom.side (h : Nat) (a : PolyUnaryFrom e x) :
    PolyUnaryFrom e (fun i => Wide.side h (x i)) := by
  apply PolyUnaryFrom.cutoff (a.add (.const 1)) (fun i => Nat.succ_le_succ (Nat.findGreatest_le _))
  let F (i) := Fin (x i+1)
  have j : PolyUnaryFrom (child e F) (fun p => (p.2 : Fin _).val) := counter e F
  have work := ((j.pow (degree h)).lt (a.down F)).ite (PolyFrom.const true)
    (PolyFrom.map j (Poly.ident.eq (Poly.const ([] : Word))))
  refine work.congr ?_
  rintro ⟨i, u⟩
  have le : u.val ≤ x i := Nat.le_of_lt_succ u.isLt
  have eq : u.val < Wide.side h (x i) ↔ u.val ^ degree h < x i ∨ u.val = 0 := by
    unfold Wide.side
    constructor
    · intro small
      by_cases zero : u.val = 0
      · exact Or.inr zero
      have m := Nat.findGreatest_of_ne_zero (P := fun j => j ^ degree h < x i)
        (n := x i) rfl (by omega)
      exact Or.inl ((Nat.pow_le_pow_left (Nat.le_of_lt_succ small) _).trans_lt m)
    rintro (good|zero)
    · exact Nat.lt_succ_of_le (Nat.le_findGreatest (P := fun j => j ^ degree h < x i) le good)
    omega
  apply Bool.eq_iff_iff.mpr
  simpa [unary, Wide.side] using eq.symm

end B0013.Wide.Uniform
