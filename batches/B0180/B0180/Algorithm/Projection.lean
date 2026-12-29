module

public import B0180.Algorithm.CenterReduction
public import B0180.Center.FiberMaximum
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base i R : ℕ} [NeZero d] {v : ℕ → Fin d → ℤ} {F : State → Prop}

structure ProjectionInput (v : ℕ → Fin d → ℤ) (i Q base : ℕ) (F : State → Prop) :
    Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  index : ∀ σ, F σ → σ.arrays 1 80 = i
  ys : ∀ σ, F σ → YTable v i σ
  ps : ∀ σ, F σ → PivotTable v i σ
  den : ∀ σ, F σ → σ.arrays 1 98 = elimDen v i
  vars : ∀ k, k = 70 ∨ k = 74 ∨ k = 75 ∨ 81 ≤ k ∧ k ≤ 85 → VarStable F k
  arrays : ∀ a, a = 10 ∨ a = 25 ∨ a = 26 → ArrayStable F a

def projectionCommand (a b : ℕ) : Command :=
  .seq (.seq (copyCommand a 10) (elimCommand 10))
    (fillSlot b (.var 98 * .get 10 (.var 70)))

def projectionCost (d : ℕ) := 200 + d * 300 + d * (250 + d * 300)

theorem triple_projection (hf : ProjectionInput v i Q base F)
    {a b : ℕ} {w : Fin d → ℤ} (hs : ∀ σ, F σ → Slot d a w σ)
    (hb : b = 25 ∨ b = 26) (hw : nrm w ≤ R) (hR : 1 ≤ R)
    (hv : ∀ m < i, nrm (v m) ≤ R) (hi : i ≤ d) (hdQ : d * d + d < Q)
    (hQ : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    Triple Q base (projectionCommand a b) F
      (fun σ => F σ ∧ Slot d b (projectionNum v i w) σ) (projectionCost d) := by
  have cp := triple_copy (hf.vars 70 (by decide)) (hf.arrays 10 (by decide))
    hf.dim hs (by omega)
  have he : ∀ m ≤ i, ∀ z, nrm z ≤ R → ∀ t, |elimNum v m z t| ≤ (elimBound R i : ℤ) :=
    fun m hm z hz t => (abs_elimNum_le hv m hm z hz t).trans
      (by exact_mod_cast elimBound_mono R hm)
  have el := triple_elim (z := w) (hf.vars 81 (by decide)) (hf.vars 82 (by decide))
    (hf.vars 83 (by decide)) (hf.vars 84 (by decide)) (hf.vars 85 (by decide))
    (hf.arrays 10 (by decide)) hf.dim hf.index hf.ys hf.ps hi hdQ
    (fun m hm t => ⟨he m hm.le _ (hv m hm) t, he m hm.le _ hw t⟩) hQ
  let G := fun σ => F σ ∧ Slot d 10 (elimNum v i w) σ
  have val : ∀ σ, G σ → ∀ t : Fin d, σ.arrays 1 70 = t.1 →
      (Term.var 98 * .get 10 (.var 70)).val Q base σ = projectionNum v i w t := by
    intro σ h t ht
    have e := (Term.val_get_nat (Q := Q) (base := base) 10
      (Term.val_var_nat ht) (by have := t.2; omega)).trans (h.2 t)
    have bound := abs_mul_le_sq (abs_elimDen_le hR hv) (he i le_rfl _ hw t)
    exact val_mul_int (val_var_int (hf.den σ h.1)) e
      (bound.trans (by omega))
  have fill := triple_fillSlot (F := G) (a := b) (w := projectionNum v i w)
    ((hf.vars 70 (by decide)).and (varStable_slot _ _ _))
    ((hf.arrays b (Or.inr hb)).and (arrayStable_slot (by omega) _))
    (fun σ h => hf.dim σ h.1) val (by omega)
  refine ((cp.seq el).seq fill).mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) ?_
  simp only [projectionCost, Term.toExpression_mul, Term.toExpression_var,
    Term.toExpression_get, Expression.length, length_systemCell, length_wrapExpression]
  have := Nat.mul_le_mul_right (250 + d * 300) hi
  omega

def compareProjection (a b : ℕ) : Command :=
  .seq (.seq (projectionCommand a 25) (projectionCommand b 26)) (lexCommand 25 26)

def comparisonCost (d : ℕ) := projectionCost d + projectionCost d + (100 + d * 250)

theorem triple_compareProjection (hf : ProjectionInput v i Q base F)
    {a b : ℕ} {w z : Fin d → ℤ}
    (ha : ∀ σ, F σ → Slot d a w σ) (hb : ∀ σ, F σ → Slot d b z σ)
    (hw : nrm w ≤ R) (hz : nrm z ≤ R) (hR : 1 ≤ R)
    (hv : ∀ m < i, nrm (v m) ≤ R) (hi : i ≤ d) (hdQ : d * d + d < Q)
    (hQ : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    Triple Q base (compareProjection a b) F
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 74)
        (toLex (projectionNum v i w) < toLex (projectionNum v i z))) (comparisonCost d) := by
  have left := triple_projection hf ha (Or.inl rfl) hw hR hv hi hdQ hQ
  have right := triple_projection hf hb (Or.inr rfl) hz hR hv hi hdQ hQ
  let G := fun σ => (F σ ∧ Slot d 25 (projectionNum v i w) σ) ∧ Slot d 26 (projectionNum v i z) σ
  have both : Triple Q base (.seq (projectionCommand a 25) (projectionCommand b 26)) F G
      (projectionCost d + projectionCost d) := by
    refine left.seq ?_
    intro σ h
    obtain ⟨⟨hf', hr⟩, hc⟩ := right σ h.1
    have safe : (projectionCommand b 26).writesArray 25 = false := by
      simp [projectionCommand, copyCommand, elimCommand, elimLevel, elimRow, fillSlot,
        Command.writesArray]
    exact ⟨⟨⟨hf', fun t => (congrFun (Command.exec_array_eq _ 25 safe σ) _).trans
      (h.2 t)⟩, hr⟩, hc⟩
  have gv : ∀ k, k = 70 ∨ k = 74 ∨ k = 75 → VarStable G k :=
    fun k hk => ((hf.vars k (by omega)).and (varStable_slot _ _ _)).and (varStable_slot _ _ _)
  have lex := triple_lex (a := 25) (b := 26) (gv 70 (by decide)) (gv 74 (by decide))
    (gv 75 (by decide)) (fun σ h => hf.dim σ h.1.1) (fun _ h => h.1.2) (fun _ h => h.2)
    (by omega)
  exact (both.seq lex).mono (fun _ h => h) (fun _ h => ⟨h.1.1.1, h.2⟩) le_rfl

end B0180.Ram
