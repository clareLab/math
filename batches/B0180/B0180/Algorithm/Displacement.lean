module

public import B0180.Algorithm.Length
public import B0180.Algorithm.HeightSearch
public import B0180.Cover.Assemble
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r R : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {x y : Fin n} {F : State → Prop}

structure DisplacementInput (s : Fin d → Equiv.Perm (Fin n)) (x y : Fin n) (R : ℕ)
    (F : State → Prop) : Prop extends ScanFrame F where
  base : ∀ σ, F σ → BaseFrame s σ
  center : ∀ σ, F σ → σ.arrays 1 50 = x.1
  point : ∀ σ, F σ → σ.arrays 1 121 = y.1
  radius : ∀ σ, F σ → σ.arrays 1 90 = R
  size : ∀ σ, F σ → σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ)
  vars : ∀ k, 51 ≤ k ∧ k ≤ 56 ∨ k = 96 ∨ k = 122 → VarStable F k

def displacementTest : Command :=
  .seq (.seq orbitMapCommand (lengthCommand 9))
    (.assign 96 (.eq (.var 121) (.var 51) * (1 - .lt (.var 90) (.var 122))))

def displacementCommand := selectCommand displacementTest

def displacementCost (d R : ℕ) := selectCost d R (400 + d * (1200 + R * 500))

theorem triple_displacementTest (hf : DisplacementInput s x y R F)
    (hb : Sizes d n Q base) (h4 : 4 ≤ Q) (hR : R ≤ Q) (hdR : d * R ≤ Q)
    {w : Fin d → ℤ} (hw : nrm w ≤ R) :
    Triple Q base displacementTest (fun σ => F σ ∧ Slot d 9 w σ)
      (fun σ => F σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (y = orbitMap s x w ∧ l1 w ≤ R))
      (400 + d * (1200 + R * 500)) := by
  let G := fun σ => F σ ∧ Slot d 9 w σ
  have v : ∀ k, VarStable F k → VarStable G k := fun k h => h.and (varStable_slot _ _ _)
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (v 51 (hf.vars _ (by decide)))
    (v 52 (hf.vars _ (by decide))) (v 53 (hf.vars _ (by decide)))
    (v 54 (hf.vars _ (by decide))) (v 55 (hf.vars _ (by decide))) (v 56 (hf.vars _ (by decide)))
  have orbitMapStep := ((triple_orbitMapCommand (s := s) (x := x) (w := w) hb h4 hR
    (fun t => (natAbs_le_nrm w t).trans hw)).frameRule fv fa fo).mono (P' := G)
    (fun σ h => ⟨⟨hf.base σ h.1, h.2, hf.center σ h.1⟩, h⟩)
    (fun σ h => (⟨h.2, h.1.2⟩ : G σ ∧ σ.arrays 1 51 = (orbitMap s x w).1)) le_rfl
  let H := fun σ => G σ ∧ σ.arrays 1 51 = (orbitMap s x w).1
  have len := triple_length (F := H) (a := 9) (w := w)
    ((v _ hf.v70).and (varStable_var (by decide) _))
    ((v 122 (hf.vars _ (by decide))).and (varStable_var (by decide) _))
    (fun σ h => val_inputDim (hf.base σ h.1.1).1 hb) (fun _ h => h.1.2)
    (by have := hb.q; omega) (by omega)
    ((l1_le_mul_nrm w).trans ((Nat.mul_le_mul_left _ hw).trans hdR))
  refine ((orbitMapStep.seq len).seq (Triple.assign fun σ h => ?_)).mono
    (fun _ h => h) (fun _ h => h) ?_
  · obtain ⟨⟨⟨hg, hs⟩, he⟩, hl⟩ := h
    refine ⟨hf.vars 96 (by decide) σ _ hg, varStable_slot 9 w 96 σ _ hs, ?_⟩
    rw [write_var_self, Term.val_mul, Term.val_eq, Term.val_var, Term.val_var, hf.point σ hg,
      he, Term.val_sub, Term.val_ofNat, Nat.cast_one, Term.val_lt, Term.val_var, Term.val_var,
      hf.radius σ hg, hl]
    refine (isFlag_and_not h4 (isFlag_ite _) (isFlag_ite _)).congr (and_congr ?_ ?_)
    · exact ⟨fun h => Fin.ext (by exact_mod_cast h), fun h => by rw [h]⟩
    · omega
  · simp only [Term.toExpression_mul, Term.toExpression_eq, Term.toExpression_sub,
      Term.toExpression_lt, Term.toExpression_ofNat, Term.toExpression_var,
      Expression.length, length_wrapExpression]
    nlinarith

theorem triple_displacement [NeZero d] {ry : ℕ}
    (hf : DisplacementInput s x y (3 * c1B d * r) F) (hb : Sizes d n Q base)
    (h4 : 4 ≤ Q) (hR : 2 * (3 * c1B d * r) + 1 ≤ Q) (hdR : d * (3 * c1B d * r) ≤ Q)
    (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) (hry : ry ≤ 2 * r)
    (hov : (EC s y ry ∩ EC s x r).Nonempty) :
    Triple Q base displacementCommand F (fun σ => F σ ∧ Slot d 9 (cfC s x r y) σ)
      (displacementCost d (3 * c1B d * r)) := by
  have safe : TestSafe displacementTest := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨w, hw, hlen⟩ := exists_c_of_overlap hx hr hry hov
  exact triple_select (P := fun u => y = orbitMap s x u ∧ l1 u ≤ 3 * c1B d * r)
    hf.toScanFrame (fun σ h => val_inputDim (hf.base σ h).1 hb) hf.radius hf.size
    (fun _ h => triple_displacementTest hf hb h4 (by omega) hdR (mem_box.1 h))
    safe hR (by have := hb.q; omega) ⟨w, mem_box.2 ((nrm_le_l1 w).trans hlen), hw, hlen⟩

end B0180.Ram
