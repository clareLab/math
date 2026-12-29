module

public import B0177.Comparison.Basic
public import B0177.Comparison.Extension

@[expose] public section

namespace B0177

open Matrix

universe u

variable (R : Type u) [Ring R]

def matrixSetoid : Setoid (FinMat R) where
  r P Q := MatrixLE P Q ∧ MatrixLE Q P
  iseqv := ⟨fun P => ⟨.refl P, .refl P⟩, fun h => ⟨h.2, h.1⟩,
    fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

def MatrixMonoid : Type (max 1 u) :=
  Quotient (matrixSetoid R)

namespace MatrixMonoid

variable {R}

def mk (P : FinMat R) : MatrixMonoid R :=
  Quotient.mk (matrixSetoid R) P

theorem mk_eq_mk {P Q : FinMat R} (h₁ : MatrixLE P Q) (h₂ : MatrixLE Q P) :
    mk P = mk Q :=
  Quotient.sound ⟨h₁, h₂⟩

theorem le_of_mk_eq {P Q : FinMat R} (h : mk P = mk Q) : MatrixLE P Q :=
  (Quotient.exact h).1

instance : Zero (MatrixMonoid R) :=
  ⟨mk FinMat.zero⟩

instance : Add (MatrixMonoid R) :=
  ⟨Quotient.map₂ FinMat.sum fun _ _ hP _ _ hQ =>
    ⟨MatrixLE.sum_le_sum hP.1 hQ.1, MatrixLE.sum_le_sum hP.2 hQ.2⟩⟩

theorem mk_add (P Q : FinMat R) : mk P + mk Q = mk (P.sum Q) :=
  rfl

theorem mk_zero : (mk FinMat.zero : MatrixMonoid R) = 0 :=
  rfl

instance : AddCommMonoid (MatrixMonoid R) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun P Q Z =>
    mk_eq_mk (MatrixLE.sum_assoc P Q Z) (MatrixLE.sum_assoc' P Q Z)
  zero_add a := Quotient.inductionOn a fun P =>
    mk_eq_mk (MatrixLE.zero_sum P) (MatrixLE.le_zero_sum P)
  add_zero a := Quotient.inductionOn a fun P =>
    mk_eq_mk ((MatrixLE.sum_comm P FinMat.zero).trans (MatrixLE.zero_sum P))
      ((MatrixLE.le_zero_sum P).trans (MatrixLE.sum_comm FinMat.zero P))
  add_comm a b := Quotient.inductionOn₂ a b fun P Q =>
    mk_eq_mk (MatrixLE.sum_comm P Q) (MatrixLE.sum_comm Q P)
  nsmul := nsmulRec

def le (x y : MatrixMonoid R) : Prop :=
  Quotient.liftOn₂ x y MatrixLE fun _ _ _ _ hP hQ =>
    propext ⟨fun h => hP.2.trans (h.trans hQ.1), fun h => hP.1.trans (h.trans hQ.2)⟩

theorem le_mk {P Q : FinMat R} : le (mk P) (mk Q) ↔ MatrixLE P Q :=
  Iff.rfl

def unit : MatrixMonoid R :=
  mk ⟨Fin 1, Fin 1, 1⟩

theorem mk_eq_of_submatrix_equiv {P Q : FinMat R} (f : P.rows ≃ Q.rows) (g : P.cols ≃ Q.cols)
    (h : P.mat = Q.mat.submatrix f g) : mk P = mk Q :=
  mk_eq_mk (MatrixLE.of_eq_submatrix f g h) (MatrixLE.le_of_eq_submatrix_equiv f g h)

theorem mk_zero_fin : (mk ⟨Fin 0, Fin 0, 0⟩ : MatrixMonoid R) = 0 := by
  refine mk_eq_mk (MatrixLE.of_eq_submatrix (fun i => i.elim0) (fun i => i.elim0) ?_)
    (MatrixLE.zero_le _)
  exact Matrix.ext fun i _ => i.elim0

theorem mk_one_fin (n : ℕ) : (mk ⟨Fin n, Fin n, 1⟩ : MatrixMonoid R) = n • unit := by
  induction n with
  | zero =>
    rw [zero_nsmul, ← mk_zero_fin,
      show (1 : Matrix (Fin 0) (Fin 0) R) = 0 from Matrix.ext fun i _ => i.elim0]
  | succ n ih =>
    rw [succ_nsmul, ← ih, unit, mk_add]
    refine mk_eq_of_submatrix_equiv finSumFinEquiv.symm finSumFinEquiv.symm ?_
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      (fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 (1 : Matrix (Fin 1) (Fin 1) R)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem mk_one_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    (mk ⟨ι, ι, 1⟩ : MatrixMonoid R) = Fintype.card ι • unit := by
  rw [← mk_one_fin]
  refine mk_eq_of_submatrix_equiv (Fintype.equivFin ι) (Fintype.equivFin ι) ?_
  exact (Matrix.submatrix_one_equiv _).symm

def orderUnitPreorder : OrderUnitPreorder (MatrixMonoid R) where
  le := le
  refl x := Quotient.inductionOn x fun P => MatrixLE.refl P
  trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ => MatrixLE.trans h₁ h₂
  add_right x y z := Quotient.inductionOn₃ x y z fun _ _ Z h => MatrixLE.sum_le_sum_right h Z
  zero_le x := Quotient.inductionOn x fun P => MatrixLE.zero_le P
  unit := unit
  bound x := Quotient.inductionOn x fun P => by
    refine ⟨Fintype.card P.cols, ?_⟩
    rw [← mk_one_eq]
    have h := MatrixLE.mul_le P.mat (1 : Matrix P.cols P.cols R) (1 : Matrix P.cols P.cols R)
    rw [Matrix.mul_one, Matrix.mul_one] at h
    exact h

end MatrixMonoid

end B0177
