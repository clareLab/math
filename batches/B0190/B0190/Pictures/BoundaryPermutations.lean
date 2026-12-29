module

public import B0190.Pictures.Propagation

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Statements Diagram Diagram.CutStep B0062

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
  {M D N : ℕ} (d : I → Fin (M + 1) → ℕ)

def mapConfigurations (D : ℕ) (e : X ≃ Y) : Configurations d X D ≃ Configurations d Y D :=
  copyEquiv D (Equiv.prodCongr e (Equiv.refl _)) fun p => by
    change auxiliaryDenominator d Y (e p.1, p.2) = auxiliaryDenominator d X p
    rw [auxiliaryDenominator_eq, ← Fintype.card_congr e, auxiliaryDenominator_eq]

theorem card_configuration_fraction [Nonempty X] (hd : IsCommonMultiple X (LevelFibre d) D)
    (P : X → Prop) (n : ℕ) (hn : (Finset.univ.filter P).card * n = Fintype.card X) :
    (Finset.univ.filter fun p : Configurations d X D => P p.1.1).card * n = D := by
  let Q := Copies D (stateDenominator X (LevelFibre d))
  refine Eq.trans ?_ (card_states X (LevelFibre d) D hd)
  refine Eq.trans ?_ (card_product_fraction (Y := Q) P n hn)
  congr 1
  apply Finset.card_equiv (configurationEquiv d X D)
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

namespace Statements.Diagram

variable {d} {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {Δ : Diagram P G a a} {A : ∀ i, Δ.CellTable V d N i}

def initialTuple (Δ : Diagram P G a a) (V : Type) :
    Assignments Δ V ∅ ≃ (Fin a.length → V) :=
  Equiv.arrowCongr Δ.startEquiv.symm (Equiv.refl V)

def terminalTuple (Δ : Diagram P G a a) (p : Site (P.sourceWord a Δ.rule) → Equiv.Perm V) :
    Assignments Δ V Finset.univ ≃ (Fin a.length → V) :=
  (Equiv.arrowCongr Δ.endEquiv.symm (Equiv.refl V)).trans
    (Equiv.piCongrRight fun j => p (Δ.endEquiv j).val)

namespace CutPermutations

variable (C : CutPermutations A D) (p : Site (P.sourceWord a Δ.rule) → Equiv.Perm V)
  (e : Configurations d (Fin a.length → V) D ≃ Fin D)

def start : Equiv.Perm (Fin D) :=
  ((C.index ∅).symm.trans (mapConfigurations d D (Δ.initialTuple V))).trans e

def finish : Equiv.Perm (Fin D) :=
  ((C.index Finset.univ).symm.trans (mapConfigurations d D (Δ.terminalTuple p))).trans e

def reading (l : List (Fin Δ.cells)) : Equiv.Perm (Fin D) :=
  C.start e * orderProduct C.perm ∅ l * (C.finish p e)⁻¹

variable [Nonempty V] (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)

include hd in
theorem hammingDist_reading [NeZero N]
    (hne : ∀ i j t t', t ≠ t' → (A i).factor t ≠ (A j).factor t')
    {l r : List (Fin Δ.cells)} (hl : Δ.CellOrder ∅ l) (hr : Δ.CellOrder ∅ r) :
    (hammingDist (C.reading p e l) (C.reading p e r) : ℝ) ≤
      ((Δ.cells * (Δ.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  unfold reading
  rw [hammingDist_mul_right, hammingDist_mul_left]
  have h := C.order_estimate hd hne Δ.isCut_empty hl hr
  rwa [show r.length = Δ.cells by simpa using hr.length] at h

include hd in
theorem card_initial (U : Site (P.sourceWord a Δ.rule) → Set V)
    (n : ℕ) (hn : (Finset.univ.filter fun x : Fin a.length → V =>
      ∀ j, x j ∈ U (Δ.startEquiv j).val).card * n = Fintype.card (Fin a.length → V)) :
    (Finset.univ.filter (C.rectangleAt U ∅)).card * n = D := by
  let R (x : Assignments Δ V ∅) := OnFrontier (Δ := Δ) (S := ∅) U x
  have hh : (Finset.univ.filter R).card * n = Fintype.card (Assignments Δ V ∅) := by
    rw [Fintype.card_congr (Δ.initialTuple V), ← hn]
    congr 1
    apply Finset.card_equiv (Δ.initialTuple V)
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h j => h (Δ.startEquiv j)
    · intro h j
      obtain ⟨k, rfl⟩ := Δ.startEquiv.surjective j
      exact h k
  refine Eq.trans ?_ (card_configuration_fraction d (hd ∅) R n hh)
  congr 1
  apply Finset.card_equiv (C.index ∅).symm
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end CutPermutations

end Statements.Diagram

end

end B0190
