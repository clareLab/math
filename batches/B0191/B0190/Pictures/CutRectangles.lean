module

public import B0190.Pictures.CutPermutations

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {M D N : ℕ} {Δ : Diagram P G a b} {i : Fin Δ.cells}
  {S T : Finset (Fin Δ.cells)} {V : Type} {d : I → Fin (M + 1) → ℕ}
  (U : Site (P.sourceWord a Δ.rule) → Set V)

def OnFrontier (x : Assignments Δ V S) : Prop := ∀ p, x p ∈ U p.val

def CellTable.Preserves (A : Δ.CellTable V d N i) : Prop :=
  ∀ t l, (∀ k : Fin (P.input (Δ.rule i)).length,
      A.input (t, (A.source t l).1) k ∈ U (Δ.edge.symm ⟨(some i, k), k.isLt⟩)) →
    ∀ k : Fin (P.output (Δ.rule i)).length,
      A.output (t, (A.target t l).1) k ∈ U ⟨(some i, k), k.isLt⟩

variable [Fintype I] [Fintype V] {A : Δ.CellTable V d N i}

def CellTable.selected (A : Δ.CellTable V d N i) (h : Δ.CutStep S i T)
    (x : Assignments Δ V S) : I :=
  A.factor (((splitCoordinates (h.inputs h.ready) A.input).symm x).1)

theorem CellTable.onFrontier (h : Δ.CutStep S i T)
    {F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D}
    (hf : h.Realizes A.factor A.input A.output A.source A.target F)
    (ha : A.Preserves U) (p : Configurations d (Assignments Δ V S) D)
    (hp : OnFrontier (Δ := Δ) (S := S) U p.1.1)
    (he : (p.1.2 (A.selected h p.1.1)).1 ≠ A.excluded) :
    OnFrontier (Δ := Δ) (S := T) U (F p).1.1 := by
  let e := splitCoordinates (h.inputs h.ready) A.input
  let g := splitCoordinates (h.outputs h) A.output
  let q := e.symm p.1.1
  obtain ⟨l, hl⟩ := A.covers q.1 q.2.1 (p.1.2 (A.factor q.1)) he
  have hx : p.1.1 = e (q.1, (A.source q.1 l).1, q.2.2) := by
    rw [show (A.source q.1 l).1 = q.2.1 from congrArg Prod.fst hl]
    exact (e.apply_symm_apply _).symm
  have hy : (F p).1.1 = g (q.1, (A.target q.1 l).1, q.2.2) :=
    (hf q.1 l q.2.2 p hx (congrArg Prod.snd hl).symm).1
  have hk : ∀ k : Fin (P.input (Δ.rule i)).length,
      A.input (q.1, (A.source q.1 l).1) k ∈
      U (Δ.edge.symm ⟨(some i, k), k.isLt⟩) := by
    intro k
    have hh := hp (h.inputs h.ready (.inl k))
    rw [hx] at hh
    unfold e at hh
    rw [splitCoordinates_left] at hh
    exact hh
  intro s
  rw [hy]
  obtain ⟨k | j, rfl⟩ := (h.outputs h).surjective s
  · unfold g
    rw [splitCoordinates_left]
    exact ha q.1 l hk k
  · have hh := hp (h.inputs h.ready (.inr j))
    rw [hx] at hh
    unfold e at hh
    rw [splitCoordinates_right] at hh
    unfold g
    rw [splitCoordinates_right]
    exact hh

namespace CutPermutations

variable {B : ∀ i, Δ.CellTable V d N i} (C : CutPermutations B D)

def rectangleAt (S : Finset (Fin Δ.cells)) (p : Fin D) : Prop :=
  OnFrontier (Δ := Δ) (S := S) U ((C.index S).symm p).1.1

theorem one_step [Nonempty V] (h : Δ.CutStep S i T) (ha : (B i).Preserves U)
    (hd : IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D) :
    (Finset.univ.filter fun p => C.rectangleAt U S p ∧
      ¬ C.rectangleAt U T ((C.perm S i)⁻¹ p)).card * (M + 1) ≤ D := by
  obtain ⟨F, hf, he⟩ := C.action h
  let E := Finset.univ.filter fun p : Configurations d (Assignments Δ V S) D =>
    (p.1.2 ((B i).selected h p.1.1)).1 = (B i).excluded
  have hc : E.card * (M + 1) = D :=
    card_configurations_level d _ hd ((B i).selected h) (fun _ => (B i).excluded)
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card_of_injOn
    (C.index S).symm ?_ (C.index S).symm.injective.injOn)) hc.le
  intro p hp
  obtain ⟨q, rfl⟩ := (C.index S).surjective p
  have hh := (Finset.mem_filter.mp hp).2
  simp only [rectangleAt, he, Equiv.symm_apply_apply] at hh
  rw [Equiv.symm_apply_apply]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact Classical.byContradiction fun hn => hh.2 (CellTable.onFrontier U h hf ha q hh.1 hn)

end CutPermutations

end

end B0190.Statements.Diagram
