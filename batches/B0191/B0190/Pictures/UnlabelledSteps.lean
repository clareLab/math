module

public import B0190.Pictures.PermutationTensors

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} [Fintype I] {d : I → Fin (M + 1) → ℕ}
  {Δ : Diagram P G a a} {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  {f : Fin Δ.cells → Fin N → I} {hf : ∀ i t, d (f i t) = ruleDimension P V N M (Δ.rule i).1}
  {S T : Finset (Fin Δ.cells)} {i : Fin Δ.cells}

def incomingFamily {X : Type*} [One X] (Δ : Diagram P G a a)
    (ρ : ((x : α) × G x) → X) (S : Finset (Fin Δ.cells)) (o : Option (Fin Δ.cells))
    (w : Δ.Frontier S) : X :=
  if (Δ.edge w.val).val.1 = o then ρ (Δ.label w.val) else 1

def changeInputs (Δ : Diagram P G a a) (p : ((x : α) × G x) → Equiv.Perm V)
    (S : Finset (Fin Δ.cells)) (o : Option (Fin Δ.cells)) :
    Equiv.Perm (Assignments Δ (V × Fin N) S) :=
  permuteValues (Δ.incomingFamily p S o)

omit [Fintype I] in
theorem CutStep.changeInputs (h : Δ.CutStep S i T)
    (t : Fin N) (x : IndexedTuple V N (P.input (Δ.rule i)).length)
    (u : Δ.Crossing S T → V × Fin N) :
    (Δ.changeInputs p S (some i)).symm
      (splitCoordinates (h.inputs h.ready) (cellModel A hn 1 Δ d f hf i).input (t, x, u)) =
    splitCoordinates (h.inputs h.ready) (cellModel A hn p Δ d f hf i).input (t, x, u) := by
  funext w
  have he (y : Assignments Δ (V × Fin N) S) :
      (Δ.changeInputs p S (some i)).symm y w =
        ((Δ.incomingFamily p S (some i) w).symm (y w).1, (y w).2) := rfl
  rw [he]
  obtain ⟨j | r, rfl⟩ := (h.inputs h.ready).surjective w
  · rw [splitCoordinates_left, splitCoordinates_left, incomingFamily]
    have hj : (Δ.edge (h.inputs h.ready (.inl j)).val).val.1 = some i :=
      congrArg (fun w => w.val.1)
        (Δ.edge.apply_symm_apply ⟨(some i, j), j.isLt⟩)
    rw [ite_eq_left hj]
    rfl
  · have hh : (Δ.edge (h.inputs h.ready (.inr r)).val).val.1 ≠ some i :=
      fun hi => r.property.2 i hi (by rw [h.eq]; simp)
    rw [splitCoordinates_right, splitCoordinates_right, incomingFamily, ite_eq_right hh]
    rfl

variable (C : CutPermutations (cellModel A hn p Δ d f hf) D)

def CutPermutations.unlabelled : CutPermutations (cellModel A hn 1 Δ d f hf) D where
  index := C.index
  perm S i := permuteEdges (C.index S) (Δ.incomingFamily p S (some i)) * C.perm S i
  action := by
    intro S i T h
    obtain ⟨F, hF, he⟩ := C.action h
    let a := Δ.changeInputs (N := N) p S (some i)
    let e := mapConfigurations d D a
    refine ⟨e.symm.trans F, ?_, ?_⟩
    · intro t l u y hy ht
      have hh : (e.symm y).1.1 = a.symm y.1.1 := rfl
      have hu := hF t l u (e.symm y) (by
        rw [hh, hy]
        exact h.changeInputs (A := A) (hn := hn) (hf := hf) _ _ _) ht
      exact hu
    · intro x
      rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.trans_apply, ← he]
      apply congrArg (C.perm S i).symm
      change ((C.index S).permCongr e).symm (C.index S x) = _
      apply ((C.index S).permCongr e).symm_apply_eq.mpr
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end

end B0190.Statements.Diagram
