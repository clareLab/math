module

public import B0190.Pictures.PathCounts
public import B0190.Pictures.BoundaryPermutations

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} {M D N : ℕ} {d : I → Fin (M + 1) → ℕ} {Δ : Diagram P G a a}
  {l : List (Fin Δ.cells)} {A : ∀ i, Δ.CellTable V d N i} [Fintype I] [Fintype V]
  (p : Site (P.sourceWord a Δ.rule) → Equiv.Perm V)
  (e : Configurations d (Fin a.length → V) D ≃ Fin D)

def BoundaryValues (A : ∀ i, Δ.CellTable V d N i)
    (p : Site (P.sourceWord a Δ.rule) → Equiv.Perm V)
    (e : Configurations d (Fin a.length → V) D ≃ Fin D)
    (l : List (Fin Δ.cells)) (x y : Fin D) : Prop :=
  ∃ u : Δ.EdgeValues V,
    (∀ j, (e.symm x).1.1 j = u (Δ.startEquiv j).val) ∧
    (∀ j, (e.symm y).1.1 j = p (Δ.endEquiv j).val (u (Δ.endEquiv j).val)) ∧
    EvaluationPath A u l (e.symm x).1.2 (e.symm y).1.2 ∧
    (e.symm y).2.val = (e.symm x).2.val

namespace CutPermutations

variable (C : CutPermutations A D)

theorem boundaryValues_iff (x y : Fin D) :
    BoundaryValues A p e l x y ↔
      C.Solves ∅ l ((C.start e)⁻¹ x) ((C.finish p e)⁻¹ y) := by
  let s := mapConfigurations d D (Δ.initialTuple V)
  let t := mapConfigurations d D (Δ.terminalTuple p)
  have he : C.state ∅ ((C.start e)⁻¹ x) = s.symm (e.symm x) := by
    change (C.index ∅).symm (C.index ∅ (s.symm (e.symm x))) = _
    rw [Equiv.symm_apply_apply]
  have hf : C.state Finset.univ ((C.finish p e)⁻¹ y) = t.symm (e.symm y) := by
    change (C.index Finset.univ).symm (C.index Finset.univ (t.symm (e.symm y))) = _
    rw [Equiv.symm_apply_apply]
  unfold Solves
  rw [he, hf]
  constructor
  · rintro ⟨u, hx, hy, hp, hc⟩
    refine ⟨u, ?_, ?_, hp, hc⟩
    · exact (Δ.initialTuple V).symm_apply_eq.mpr (funext hx)
    · exact (Δ.terminalTuple p).symm_apply_eq.mpr (funext hy)
  · rintro ⟨u, hx, hy, hp, hc⟩
    refine ⟨u, ?_, ?_, hp, hc⟩
    · exact congrFun ((Δ.initialTuple V).symm_apply_eq.mp hx)
    · exact congrFun ((Δ.terminalTuple p).symm_apply_eq.mp hy)

theorem reading_eq (hl : Δ.CellOrder ∅ l) {x y : Fin D}
    (h : BoundaryValues A p e l x y) : (C.reading p e l)⁻¹ x = y := by
  have he := C.inv_orderProduct_apply_eq Δ.isCut_empty hl _ _ ((C.boundaryValues_iff p e x y).mp h)
  unfold reading
  rw [mul_inv_rev, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he]
  exact Equiv.apply_symm_apply _ _

theorem card_no_boundaryValues [Nonempty V]
    (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
    (hl : Δ.CellOrder ∅ l) :
    (Finset.univ.filter fun x => ¬ BoundaryValues A p e l x ((C.reading p e l)⁻¹ x)).card *
      (M + 1) ≤ Δ.cells * D := by
  have h := C.card_unsolved hd Δ.isCut_empty hl
  rw [show l.length = Δ.cells by simpa using hl.length] at h
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card_of_injOn
    (C.start e).symm ?_ ((C.start e)⁻¹).injective.injOn)) h
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => (Finset.mem_filter.mp hx).2 ?_⟩
  apply (C.boundaryValues_iff p e _ _).mpr
  rw [reading, mul_inv_rev, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [show ∀ z, (C.finish p e)⁻¹ (C.finish p e z) = z from Equiv.symm_apply_apply _]
  exact he

end CutPermutations

end

end B0190.Statements.Diagram
