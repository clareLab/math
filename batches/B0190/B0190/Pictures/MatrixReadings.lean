module

public import B0190.Pictures.TensorMatrices
public import B0190.Pictures.MatrixPropagation
public import B0190.Pictures.FiniteReadings

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Matrix Statements Diagram Diagram.CutStep

variable {V J I k : Type*} [Field k] [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] {M N D : ℕ} {d : I → Fin (M + 1) → ℕ}

def productCoordinates (J V : Type*) (N : ℕ) :
    (J → V × Fin N) ≃ (J → V) × (J → Fin N) where
  toFun x := (fun j => (x j).1, fun j => (x j).2)
  invFun x j := (x.1 j, x.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev complementSpace (d : I → Fin (M + 1) → ℕ) (J V : Type*) [Fintype J]
    [DecidableEq J] [Fintype V] (N D : ℕ) :=
  (J → Fin N) × Copies D (stateDenominator (J → V × Fin N) (LevelFibre d))

def tensorCoordinates (e : Configurations d (J → V × Fin N) D ≃ Fin D) :
    Fin D ≃ (J → V) × complementSpace d J V N D :=
  e.symm.trans ((configurationEquiv d _ D).trans
    ((Equiv.prodCongr (productCoordinates J V N) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

def edgeRepresentation (e : Configurations d (J → V × Fin N) D ≃ Fin D) :
    (J → GL V k) →* GL (Fin D) k :=
  (amplification (tensorCoordinates e)).comp tensorRepresentation

theorem edgeRepresentation_column (e : Configurations d (J → V × Fin N) D ≃ Fin D)
    (A : J → GL V k) (x : Fin D)
    (h : ∀ j v, (A j).val v ((e.symm x).1.1 j).1 =
      if v = ((e.symm x).1.1 j).1 then 1 else 0) :
    IsBasisColumn (edgeRepresentation e A) x x :=
  amplification_column (tensorCoordinates e) (tensorRepresentation A) x x rfl
    (tensorRepresentation_column A _ _ h)

def correction (p : Equiv.Perm V) (A : GL V k) : GL V k :=
  (pmatHom k).toHomUnits p⁻¹ * A⁻¹

theorem correction_column (p : Equiv.Perm V) (A : GL V k) (x : V)
    (h : ∀ y, (A⁻¹).val y x = if y = p x then 1 else 0) (v : V) :
    (correction p A).val v x = if v = x then 1 else 0 := by
  change (B0062.pmat k p⁻¹ * (A⁻¹).val) v x = _
  rw [Matrix.mul_apply]
  simp [h, B0062.pmat_apply, eq_comm]

namespace Statements.Diagram.FiniteReadings

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {E : Finset (Diagram P G a a)} {U : Type} [Fintype U] [DecidableEq U]
  {A : RuleModel P U N M} {p : ((x : α) × G x) → Equiv.Perm U}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  (R : FiniteReadings E A p hn D) (ρ : ((x : α) × G x) → GL U k) (Δ : E)

def edgeCorrection (S : Finset (Fin Δ.val.cells)) (o : Option (Fin Δ.val.cells)) :
    GL (Fin D) k :=
  edgeRepresentation ((R.cuts Δ).index S) fun w =>
    if (Δ.val.edge w.val).val.1 = o then
      correction (p (Δ.val.label w.val)) (ρ (Δ.val.label w.val)) else 1

def matrixStep (S : Finset (Fin Δ.val.cells)) (i : Fin Δ.val.cells) : GL (Fin D) k :=
  (R.edgeCorrection ρ Δ S (some i))⁻¹ * (pmatHom k).toHomUnits ((R.cuts Δ).perm S i)

def matrixReading (l : List (Fin Δ.val.cells)) : GL (Fin D) k :=
  let C := R.cuts Δ
  let f := C.finish (fun s => Equiv.prodCongr (p (Δ.val.label s)) (Equiv.refl (Fin N))) R.boundary
  (pmatHom k).toHomUnits (C.start R.boundary) * orderProduct (R.matrixStep ρ Δ) ∅ l *
    (R.edgeCorrection ρ Δ Finset.univ none)⁻¹ * (pmatHom k).toHomUnits f⁻¹

end Statements.Diagram.FiniteReadings

end

end B0190
