module

public import B0190.Pictures.UnlabelledSteps
public import B0190.Pictures.CompositeInputs

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  (ρ : ((x : α) × G x) → GL V k) (Δ : E)

def unlabelled : FiniteReadings E A 1 hn D where
  common := R.common
  boundary := R.boundary
  cuts Δ := (R.cuts Δ).unlabelled

def labelMatrix (S : Finset (Fin Δ.val.cells)) (o : Option (Fin Δ.val.cells)) :=
  edgeRepresentation ((R.cuts Δ).index S) (Δ.val.incomingFamily ρ S o)

def labelPerm (S : Finset (Fin Δ.val.cells)) (o : Option (Fin Δ.val.cells)) :=
  permuteEdges ((R.cuts Δ).index S) (Δ.val.incomingFamily p S o)

theorem edgeCorrection_inv (S : Finset (Fin Δ.val.cells)) (o : Option (Fin Δ.val.cells)) :
    (R.edgeCorrection ρ Δ S o)⁻¹ = R.labelMatrix ρ Δ S o *
      (pmatHom k).toHomUnits (R.labelPerm Δ S o) := by
  unfold labelMatrix labelPerm
  rw [← inverse_correction]
  apply congrArg Inv.inv
  unfold edgeCorrection
  congr 1
  funext w
  unfold incomingFamily
  split
  · rfl
  · simp [correction]

theorem matrixStep_eq (S : Finset (Fin Δ.val.cells)) (i : Fin Δ.val.cells) :
    R.matrixStep ρ Δ S i = R.labelMatrix ρ Δ S (some i) *
      (pmatHom k).toHomUnits ((R.unlabelled.cuts Δ).perm S i) := by
  rw [matrixStep, edgeCorrection_inv, mul_assoc, ← map_mul]
  rfl

def finalPerm :=
  (R.cuts Δ).finish (fun w => applyLabel (N := N) p (Δ.val.label w)) R.boundary

omit [DecidableEq V] in
theorem finalPerm_eq :
    R.finalPerm Δ = R.unlabelled.finalPerm Δ * R.labelPerm Δ Finset.univ none := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  let C := R.cuts Δ
  let e := C.index Finset.univ
  let f := Δ.val.changeInputs (N := N) p Finset.univ none
  let a := Δ.val.terminalTuple (fun w => applyLabel (N := N) p (Δ.val.label w))
  let b := Δ.val.terminalTuple (fun _ => (1 : Equiv.Perm (V × Fin N)))
  change R.boundary (mapConfigurations _ _ a (e.symm x)) =
    R.boundary (mapConfigurations _ _ b (e.symm (permuteEdges e _ x)))
  rw [permuteEdges_apply]
  apply congrArg R.boundary
  refine copies_ext D _ _ ?_ rfl
  refine Prod.ext ?_ rfl
  funext j
  change a (e.symm x).1.1 j = b (f (e.symm x).1.1) j
  let w := Δ.val.endEquiv j
  have he : Δ.val.incomingFamily p Finset.univ none w = p (Δ.val.label w.val) := by
    have hh : (Δ.val.edge w.val).val.1 = none := by simp [w, endEquiv]
    rw [incomingFamily, ite_eq_left hh]
  change applyLabel p (Δ.val.label w.val) ((e.symm x).1.1 w) =
    (Δ.val.incomingFamily p Finset.univ none w ((e.symm x).1.1 w).1, ((e.symm x).1.1 w).2)
  rw [he]
  rfl

theorem matrixReading_eq (l : List (Fin Δ.val.cells)) :
    R.matrixReading ρ Δ l =
      (pmatHom k).toHomUnits ((R.cuts Δ).start R.boundary) *
        orderProduct (R.matrixStep ρ Δ) ∅ l * R.labelMatrix ρ Δ Finset.univ none *
        (pmatHom k).toHomUnits (R.unlabelled.finalPerm Δ)⁻¹ := by
  unfold matrixReading
  dsimp only
  rw [edgeCorrection_inv]
  change _ * (_ * (pmatHom k).toHomUnits (R.labelPerm Δ Finset.univ none)) *
    (pmatHom k).toHomUnits (R.finalPerm Δ)⁻¹ = _
  rw [finalPerm_eq, mul_inv_rev, map_mul, map_inv]
  simp only [mul_assoc, mul_inv_cancel_left]

end

end B0190.Statements.Diagram.FiniteReadings
