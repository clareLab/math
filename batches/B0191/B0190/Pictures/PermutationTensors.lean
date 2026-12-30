module

public import B0190.Pictures.MatrixOrder

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Matrix Statements.Diagram

variable {V J I k : Type*} [Field k] [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] {M N D : ℕ} {d : I → Fin (M + 1) → ℕ}
  (e : Configurations d (J → V × Fin N) D ≃ Fin D)

def permuteValues (p : J → Equiv.Perm V) : Equiv.Perm (J → V × Fin N) :=
  Equiv.piCongrRight fun j => Equiv.prodCongr (p j) (Equiv.refl _)

def permuteEdges (p : J → Equiv.Perm V) : Equiv.Perm (Fin D) :=
  e.permCongr (mapConfigurations d D (permuteValues (N := N) p))

omit [DecidableEq V] in
theorem permuteEdges_apply (p : J → Equiv.Perm V) (x : Fin D) :
    e.symm (permuteEdges e p x) = mapConfigurations d D (permuteValues p) (e.symm x) := by
  rw [permuteEdges, Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem edgeRepresentation_perm (p : J → Equiv.Perm V) :
    edgeRepresentation e (fun j => (pmatHom k).toHomUnits (p j)) =
      (pmatHom k).toHomUnits (permuteEdges e p) := by
  apply Units.ext
  ext y x
  have hh : (tensorCoordinates e (permuteEdges e p x)).2 = (tensorCoordinates e x).2 := by
    change ((fun j => ((e.symm (permuteEdges e p x)).1.1 j).2),
      (configurationEquiv d _ D (e.symm (permuteEdges e p x))).2) = _
    rw [permuteEdges_apply]
    rfl
  have he := amplification_column (tensorCoordinates e)
    (tensorRepresentation (fun j => (pmatHom k).toHomUnits (p j))) x (permuteEdges e p x) hh
  have hg (j : J) (v : V) :
      ((pmatHom k).toHomUnits (p j)).val v ((tensorCoordinates e x).1 j) =
        if v = (tensorCoordinates e (permuteEdges e p x)).1 j then 1 else 0 := by
    change B0062.pmat k (p j) v ((e.symm x).1.1 j).1 =
      if v = ((e.symm (permuteEdges e p x)).1.1 j).1 then 1 else 0
    rw [permuteEdges_apply, B0062.pmat_apply]
    exact if_congr eq_comm rfl rfl
  refine (he (tensorRepresentation_column _ _ _ hg) y).trans ?_
  change _ = B0062.pmat k (permuteEdges e p) y x
  simp [B0062.pmat_apply, eq_comm]

theorem inverse_correction (p : J → Equiv.Perm V) (A : J → GL V k) :
    (edgeRepresentation e (fun j => correction (p j) (A j)))⁻¹ =
      edgeRepresentation e A * (pmatHom k).toHomUnits (permuteEdges e p) := by
  rw [← edgeRepresentation_perm, ← map_mul, ← map_inv]
  congr 1

end

end B0190
