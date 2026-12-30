module

public import B0190.Pictures.MatchedOrders

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  (ρ : ((x : α) × G x) → GL V k) {Δ Γ : E}
  {δ : ℝ}

def startMatch (Δ Γ : Diagram P G a a) : Δ.Frontier ∅ ≃ Γ.Frontier ∅ :=
  Δ.startEquiv.symm.trans Γ.startEquiv

namespace FiniteReadings

def firstMatrix (k : Type*) [Field k] (Δ : E) : GL (Fin D) k :=
  (pmatHom k).toHomUnits ((R.cuts Δ).start R.boundary)

def lastMatrix (Δ : E) :=
  R.labelMatrix ρ Δ Finset.univ none * (pmatHom k).toHomUnits (R.unlabelled.finalPerm Δ)⁻¹

theorem matrixReading_factor (Δ : E) (l : List (Fin Δ.val.cells)) :
    R.matrixReading ρ Δ l =
      R.firstMatrix k Δ * orderProduct (R.matrixStep ρ Δ) ∅ l * R.lastMatrix ρ Δ := by
  rw [matrixReading_eq, mul_assoc _ (R.labelMatrix _ _ _ _)]
  rfl

theorem first_connection (Δ Γ : E) :
    R.firstMatrix k Δ * R.connection Δ Γ (startMatch Δ.val Γ.val) 1 = R.firstMatrix k Γ := by
  unfold firstMatrix connection
  rw [map_one, one_mul, ← map_mul]
  apply congrArg
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  unfold CutPermutations.start
  simp only [Equiv.trans_apply]
  apply congrArg R.boundary
  erw [changeCut, reindexEdges_apply]
  refine copies_ext D _ _ (Prod.ext ?_ rfl) rfl
  funext j
  change (((R.cuts Γ).index ∅).symm x).1.1 ((startMatch Δ.val Γ.val) (Δ.val.startEquiv j)) = _
  rw [startMatch, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable {e : Δ.val.Frontier Finset.univ ≃ Γ.val.Frontier Finset.univ}

omit [DecidableEq V] in
theorem last_connection_perm (he : ∀ t, e (Δ.val.endEquiv t) = Γ.val.endEquiv t) :
    R.unlabelled.finalPerm Δ * R.unlabelled.changeCut Δ Γ e = R.unlabelled.finalPerm Γ := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  unfold finalPerm CutPermutations.finish
  simp only [Equiv.trans_apply]
  apply congrArg R.boundary
  rw [changeCut, reindexEdges_apply]
  refine copies_ext D _ _ (Prod.ext ?_ rfl) rfl
  funext j
  change (((R.unlabelled.cuts Γ).index Finset.univ).symm x).1.1 (e (Δ.val.endEquiv j)) = _
  rw [he]
  rfl

theorem last_connection (b : Δ.val.Frontier Finset.univ → GL V k)
    (he : ∀ t, e (Δ.val.endEquiv t) = Γ.val.endEquiv t)
    (hb : ∀ w : Δ.val.Frontier Finset.univ,
      LabelAgreement (Δ := Δ.val) (Γ := Γ.val) ρ δ w.val (e w).val (b w))
    (hδ : 0 ≤ δ) :
    rankDistance (R.lastMatrix ρ Δ) (R.connection Δ Γ e b * R.lastMatrix ρ Γ) ≤
      Fintype.card Δ.val.Edge * (δ * D) := by
  let L := Δ.val.incomingFamily ρ Finset.univ none
  let K := Γ.val.incomingFamily ρ Finset.univ none
  have hh (w : Δ.val.Frontier Finset.univ) :
      (((b w * K (e w)).val - (L w).val).rank : ℝ) ≤ δ * Fintype.card V := by
    have hu : (Δ.val.edge w.val).val.1 = none := by
      cases h : (Δ.val.edge w.val).val.1 with
      | none => rfl
      | some i => exact (w.property.2 i h (Finset.mem_univ _)).elim
    have hv : (Γ.val.edge (e w).val).val.1 = none := by
      cases h : (Γ.val.edge (e w).val).val.1 with
      | none => rfl
      | some i => exact ((e w).property.2 i h (Finset.mem_univ _)).elim
    simp only [K, L, incomingFamily, hu, hv, ↓reduceIte]
    exact hb w
  have hc := edgeRepresentation_distance ((R.cuts Δ).index Finset.univ)
    L (b * (K ∘ e)) hh
  have ht := edgeRepresentation_reindex ((R.cuts Δ).index Finset.univ)
    ((R.cuts Γ).index Finset.univ) e K
  let σ := R.unlabelled.changeCut Δ Γ e
  have hp : σ * (R.unlabelled.finalPerm Γ)⁻¹ = (R.unlabelled.finalPerm Δ)⁻¹ := by
    rw [← R.last_connection_perm he, mul_inv_rev]
    exact mul_inv_cancel_left _ _
  unfold lastMatrix connection labelMatrix
  rw [← mul_assoc, mul_assoc _ _ (edgeRepresentation _ _)]
  erw [← ht]
  rw [← mul_assoc, ← map_mul, mul_assoc, ← map_mul]
  erw [hp, rankDistance_mul_right]
  refine hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end FiniteReadings

end

end B0190.Statements.Diagram
