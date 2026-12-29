module

public import B0190.Pictures.MatrixIsomorphism

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Statements Diagram Diagram.FiniteReadings

variable {V : Type} {I : Type*} [Fintype V] [Fintype I] {M N D : ℕ}

theorem reindexEdges_trans {J K L : Type} [Fintype J] [DecidableEq J] [Fintype K]
    [DecidableEq K] [Fintype L] [DecidableEq L] {d : I → Fin (M + 1) → ℕ}
    (a : Configurations d (J → V × Fin N) D ≃ Fin D)
    (b : Configurations d (K → V × Fin N) D ≃ Fin D)
    (c : Configurations d (L → V × Fin N) D ≃ Fin D) (e : J ≃ K) (f : K ≃ L) :
    reindexEdges a c (e.trans f) = reindexEdges a b e * reindexEdges b c f := by
  apply Equiv.ext
  intro x
  apply a.symm.injective
  rw [Equiv.Perm.mul_apply, reindexEdges_apply, reindexEdges_apply, reindexEdges_apply]
  rfl

namespace Statements.Diagram.FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  [DecidableEq V] {E : Finset (Diagram P G a a)} {A : RuleModel P V N M}
  {p : ((x : α) × G x) → Equiv.Perm V} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  (R : FiniteReadings E A p hn D) (ρ : ((x : α) × G x) → GL V k)

def seam (Δ Γ : Diagram P G a a) : Δ.Frontier Finset.univ ≃ Γ.Frontier ∅ :=
  Δ.endEquiv.symm.trans Γ.startEquiv

omit [DecidableEq V] in
theorem changeCut_seam (Δ Γ : E) :
    R.unlabelled.changeCut Δ Γ (seam Δ.val Γ.val) =
      (R.unlabelled.finalPerm Δ)⁻¹ * (R.cuts Γ).start R.boundary := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  symm
  apply (R.unlabelled.finalPerm Δ).symm_apply_eq.mpr
  unfold finalPerm CutPermutations.start CutPermutations.finish
  simp only [Equiv.trans_apply]
  apply congrArg R.boundary
  rw [changeCut, reindexEdges_apply]
  refine copies_ext D _ _ (Prod.ext ?_ rfl) rfl
  funext j
  change _ = (((R.unlabelled.cuts Γ).index ∅).symm x).1.1
    (seam Δ.val Γ.val (Δ.val.endEquiv j))
  rw [seam, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem connection_mul (Δ Γ Θ : E)
    {S : Finset (Fin Δ.val.cells)} {T : Finset (Fin Γ.val.cells)}
    {U : Finset (Fin Θ.val.cells)}
    (e : Δ.val.Frontier S ≃ Γ.val.Frontier T) (f : Γ.val.Frontier T ≃ Θ.val.Frontier U)
    (b : Γ.val.Frontier T → GL V k) :
    R.connection Δ Γ e 1 * R.connection Γ Θ f b = R.connection Δ Θ (e.trans f) (b ∘ e) := by
  unfold connection
  rw [map_one, one_mul, ← mul_assoc]
  have he := edgeRepresentation_reindex ((R.cuts Δ).index S) ((R.cuts Γ).index T) e b
  erw [← he]
  rw [mul_assoc, ← map_mul]
  exact congrArg (fun σ => edgeRepresentation ((R.cuts Δ).index S) (b ∘ e) *
    (pmatHom k).toHomUnits σ) (reindexEdges_trans ((R.cuts Δ).index S)
      ((R.cuts Γ).index T) ((R.cuts Θ).index U) e f).symm

theorem connection_seam (Δ Γ : E) :
    R.connection Δ Γ (seam Δ.val Γ.val) (Δ.val.incomingFamily ρ Finset.univ none) =
      R.lastMatrix ρ Δ * R.firstMatrix k Γ := by
  rw [connection, changeCut_seam, map_mul, ← mul_assoc]
  rfl

end Statements.Diagram.FiniteReadings

end

end B0190
