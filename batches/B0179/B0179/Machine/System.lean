module

public import B0179.Machine.Basic
public import B0179.Gate.Term
public import Mathlib.Tactic.DeriveFintype

@[expose] public noncomputable section

namespace B0179

open B0177

inductive Letter (Q k : ℕ) where
  | generator
  | inverse
  | counter (i : Fin k)
  | clockRegion
  | clockZero
  | clockPositive
  | clockCounter
  | clockTest
  | clockStart (l : Fin 4)
  | clockStartRetraction (l : Fin 4)
  | clockStep (l : Fin 2)
  | clockStepRetraction (l : Fin 2)
  | inputRegion
  | inputContinue
  | inputStop
  | inputStart
  | inputStep (l : Fin 32)
  | inputStepRetraction (l : Fin 32)
  | entry
  | entryRetraction
  | region (side : Fin 2) (q : Fin Q)
  | branch (side : Fin 2) (q : Fin Q) (β : Fin 2)
  | test (side : Fin 2) (q : Fin Q)
  | primaryMap (q : Fin Q) (β : Fin 2) (l : Fin 32)
  | primaryRetraction (q : Fin Q) (β : Fin 2) (l : Fin 32)
  | secondaryMap (q : Fin Q) (β : Fin 2) (l : Fin 64)
  | secondaryRetraction (q : Fin Q) (β : Fin 2) (l : Fin 64)
  | merge
  | mergeMap (s : Fin 2)
  | mergeRetraction (s : Fin 2)
  | outputRegion
  | outputZero
  | outputPositive
  | outputTest
  | outputMap (l : Fin 32)
  | outputRetraction (l : Fin 32)
  deriving DecidableEq

inductive Equation (Q k : ℕ) where
  | inverseLeft
  | clockCover
  | clockStartSupport (l : Fin 4)
  | clockStartCommute (l : Fin 4)
  | clockZeroTest
  | clockZeroSub
  | clockPositiveSub
  | clockStepCover
  | clockStepSupport (l : Fin 2)
  | clockStepCommute (l : Fin 2)
  | clockStepShift (l : Fin 2)
  | clockPositiveTest
  | inputSplit
  | inputIdempotent (β : Fin 2)
  | inputCommute (β : Fin 2)
  | inputCounterCommute (β : Fin 2)
  | inputStartSub
  | inputStartZero
  | inputStepSupport (l : Fin 32)
  | inputStepCommute (l : Fin 32)
  | inputStepShift (l : Fin 32)
  | inputStepRetraction (l l' : Fin 32)
  | entrySupport
  | entryCommute
  | entryCounter (i : Fin k)
  | entryRetraction
  | split (side : Fin 2) (q : Fin Q)
  | zeroTest (side : Fin 2) (q : Fin Q)
  | positiveTest (side : Fin 2) (q : Fin Q)
  | branchCommute (side : Fin 2) (q : Fin Q) (β : Fin 2)
  | branchCounterCommute (side : Fin 2) (q : Fin Q) (β : Fin 2)
  | primarySupport (q : Fin Q) (β : Fin 2) (l : Fin 32)
  | primaryCommute (q : Fin Q) (β : Fin 2) (l : Fin 32)
  | primaryTransport (q : Fin Q) (β : Fin 2) (l : Fin 32) (i : Fin k)
  | primaryRetraction (q : Fin Q) (β : Fin 2) (l l' : Fin 32)
  | secondarySupport (q : Fin Q) (β : Fin 2) (l : Fin 64)
  | secondaryCommute (q : Fin Q) (β : Fin 2) (l : Fin 64)
  | secondaryTransport (q : Fin Q) (β : Fin 2) (l : Fin 64) (i : Fin k)
  | secondaryRetraction (q : Fin Q) (β : Fin 2) (l l' : Fin 64)
  | secondaryCover (q : Fin Q) (β : Fin 2)
  | mergeSupport (s : Fin 2)
  | mergeCommute (s : Fin 2)
  | mergeShift (s : Fin 2)
  | mergeRetraction (s s' : Fin 2)
  | outputSplit
  | outputZeroTest
  | outputPositiveTest
  | outputCommute (β : Fin 2)
  | outputCounterCommute (β : Fin 2)
  | outputSupport (l : Fin 32)
  | outputMapCommute (l : Fin 32)
  | outputMapCounter (l : Fin 32)
  | outputCover
  deriving DecidableEq

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
deriving instance Fintype for Equation

namespace Label

def Active : Label → Fin 64 → Prop
  | plain, s => s.val < 32
  | add, _ => True
  | halve, s => s.val < 16
  | divide, s => s.val < 32

instance (l : Label) (s : Fin 64) : Decidable (l.Active s) := by
  cases l <;> unfold Active <;> infer_instance

end Label

namespace RingExpr

variable {ι : Type}

def sumFin : (m : ℕ) → (Fin m → RingExpr ι) → RingExpr ι
  | 0, _ => zero
  | m + 1, f => add (f 0) (sumFin m fun l => f l.succ)

theorem eval_sumFin {S : Type*} [Ring S] (v : ι → S) (m : ℕ) (f : Fin m → RingExpr ι) :
    eval v (sumFin m f) = ∑ l, eval v (f l) := by
  induction m with
  | zero => simp [sumFin, eval]
  | succ m ih => rw [sumFin, eval, ih, Fin.sum_univ_succ]

def sub (s t : RingExpr ι) : RingExpr ι := add s (neg t)

theorem eval_sub {S : Type*} [Ring S] (v : ι → S) (s t : RingExpr ι) :
    eval v (sub s t) = eval v s - eval v t := by
  rw [sub, eval, eval, sub_eq_add_neg]

end RingExpr

namespace Machine

open RingExpr

variable (M : Machine)

abbrev Word := RingExpr (Letter M.states M.counters)

def shiftWord : Shift → M.Word
  | Shift.down => var Letter.inverse
  | Shift.stay => one
  | Shift.up => var Letter.generator

def source (q : Fin M.states) (β : Fin 2) (s : Fin 64) : M.Word :=
  if s.val < 32 then var (Letter.branch 1 q β) else var (Letter.branch 0 q β)

def zeroEquation : M.Word × M.Word := (zero, zero)

def commute (x y : M.Word) : M.Word × M.Word := (mul x y, mul y x)

def system : Equation M.states M.counters → M.Word × M.Word
  | .inverseLeft => (mul (var .inverse) (var .generator), one)
  | .clockCover =>
      (sumFin 4 fun l => mul (var (.clockStartRetraction l)) (var (.clockStart l)), one)
  | .clockStartSupport l =>
      (var (.clockStart l), mul (var .clockZero) (var (.clockStart l)))
  | .clockStartCommute l => commute M (var .generator) (var (.clockStart l))
  | .clockZeroTest => (mul (var .clockCounter) (var .clockZero), var .clockZero)
  | .clockZeroSub => (var .clockZero, mul (var .clockRegion) (var .clockZero))
  | .clockPositiveSub => (var .clockPositive, mul (var .clockRegion) (var .clockPositive))
  | .clockStepCover =>
      (var .clockRegion, sumFin 2 fun l => mul (var (.clockStepRetraction l)) (var (.clockStep l)))
  | .clockStepSupport l =>
      (var (.clockStep l), mul (var .clockPositive) (var (.clockStep l)))
  | .clockStepCommute l => commute M (var .generator) (var (.clockStep l))
  | .clockStepShift l =>
      (mul (var .clockCounter) (var (.clockStep l)),
        mul (mul (var (.clockStep l)) (var .generator)) (var .clockCounter))
  | .clockPositiveTest =>
      (var .clockPositive,
        mul (mul (var .clockTest) (sub (var .clockCounter) one)) (var .clockPositive))
  | .inputSplit => (var .inputRegion, add (var .inputContinue) (var .inputStop))
  | .inputIdempotent β =>
      let x : M.Word := if β = 0 then var .inputContinue else var .inputStop
      (mul x x, x)
  | .inputCommute β =>
      commute M (var .generator) (if β = 0 then var .inputContinue else var .inputStop)
  | .inputCounterCommute β =>
      if h : 0 < M.counters then
        commute M (var (.counter ⟨0, h⟩)) (if β = 0 then var .inputContinue else var .inputStop)
      else zeroEquation M
  | .inputStartSub => (var .inputStart, mul (var .inputRegion) (var .inputStart))
  | .inputStartZero =>
      if h : 0 < M.counters then
        (mul (var (.counter ⟨0, h⟩)) (var .inputStart), var .inputStart)
      else zeroEquation M
  | .inputStepSupport l =>
      (var (.inputStep l),
        mul (mul (var .inputRegion) (var (.inputStep l))) (var .inputContinue))
  | .inputStepCommute l => commute M (var .generator) (var (.inputStep l))
  | .inputStepShift l =>
      if h : 0 < M.counters then
        (mul (var (.counter ⟨0, h⟩)) (var (.inputStep l)),
          mul (mul (var (.inputStep l)) (var .generator)) (var (.counter ⟨0, h⟩)))
      else zeroEquation M
  | .inputStepRetraction l l' =>
      (mul (var (.inputStepRetraction l)) (var (.inputStep l')),
        if l = l' then var .inputContinue else zero)
  | .entrySupport =>
      (var .entry, mul (mul (var (.region 0 M.start)) (var .entry)) (var .inputStop))
  | .entryCommute => commute M (var .generator) (var .entry)
  | .entryCounter i =>
      (mul (var (.counter i)) (var .entry),
        if i.val = 0 then mul (var .entry) (var (.counter i)) else var .entry)
  | .entryRetraction => (mul (var .entryRetraction) (var .entry), var .inputStop)
  | .split side q =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        (var (.region side q), add (var (.branch side q 0)) (var (.branch side q 1)))
  | .zeroTest side q =>
      match M.test q with
      | none => zeroEquation M
      | some i => (mul (var (.counter i)) (var (.branch side q 0)), var (.branch side q 0))
  | .positiveTest side q =>
      match M.test q with
      | none => zeroEquation M
      | some i =>
        (var (.branch side q 1),
          mul (mul (var (.test side q)) (sub (var (.counter i)) one)) (var (.branch side q 1)))
  | .branchCommute side q β =>
      match M.test q with
      | none => zeroEquation M
      | some _ => commute M (var .generator) (var (.branch side q β))
  | .branchCounterCommute side q β =>
      match M.test q with
      | none => zeroEquation M
      | some i => commute M (var (.counter i)) (var (.branch side q β))
  | .primarySupport q β l =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        (var (.primaryMap q β l),
          mul (mul (var (.region 0 (M.edge q β).target)) (var (.primaryMap q β l)))
            (var (.branch 0 q β)))
  | .primaryCommute q β l =>
      match M.test q with
      | none => zeroEquation M
      | some _ => commute M (var .generator) (var (.primaryMap q β l))
  | .primaryTransport q β l i =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        (mul (var (.counter i)) (var (.primaryMap q β l)),
          mul (mul (var (.primaryMap q β l)) (M.shiftWord ((M.edge q β).shift i)))
            (var (.counter i)))
  | .primaryRetraction q β l l' =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        (mul (var (.primaryRetraction q β l)) (var (.primaryMap q β l')),
          if l = l' then var (.branch 0 q β) else zero)
  | .secondarySupport q β l =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        if (M.edge q β).label.Active l then
          (var (.secondaryMap q β l),
            mul (mul (var (.region 1 (M.edge q β).target)) (var (.secondaryMap q β l)))
              (if (M.edge q β).label = Label.divide then var (.branch 1 q β) else M.source q β l))
        else zeroEquation M
  | .secondaryCommute q β l =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        if (M.edge q β).label.Active l then
          commute M (var .generator) (var (.secondaryMap q β l))
        else zeroEquation M
  | .secondaryTransport q β l i =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        if (M.edge q β).label.Active l then
          (mul (var (.counter i)) (var (.secondaryMap q β l)),
            mul (mul (var (.secondaryMap q β l)) (M.shiftWord ((M.edge q β).shift i)))
              (var (.counter i)))
        else zeroEquation M
  | .secondaryRetraction q β l l' =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        if (M.edge q β).label = Label.divide then zeroEquation M
        else if (M.edge q β).label.Active l ∧ (M.edge q β).label.Active l' then
          (mul (var (.secondaryRetraction q β l)) (var (.secondaryMap q β l')),
            if l = l' then M.source q β l else zero)
        else zeroEquation M
  | .secondaryCover q β =>
      match M.test q with
      | none => zeroEquation M
      | some _ =>
        if (M.edge q β).label = Label.divide then
          (var (.branch 1 q β), sumFin 32 fun l =>
            mul (var (.secondaryRetraction q β (Fin.castLE (by omega) l)))
              (var (.secondaryMap q β (Fin.castLE (by omega) l))))
        else zeroEquation M
  | .mergeSupport s =>
      (var (.mergeMap s), mul (mul (var .merge) (var (.mergeMap s)))
        (if s = 0 then var .outputPositive else var (.region 1 M.final)))
  | .mergeCommute s => commute M (var .generator) (var (.mergeMap s))
  | .mergeShift s =>
      if h : 0 < M.counters then
        (mul (var (.counter ⟨0, h⟩)) (var (.mergeMap s)),
          mul (mul (var (.mergeMap s)) (if s = 0 then var .inverse else one))
            (var (.counter ⟨0, h⟩)))
      else zeroEquation M
  | .mergeRetraction s s' =>
      (mul (var (.mergeRetraction s)) (var (.mergeMap s')),
        if s = s' then (if s = 0 then var .outputPositive else var (.region 1 M.final))
        else zero)
  | .outputSplit => (var .outputRegion, add (var .outputZero) (var .outputPositive))
  | .outputZeroTest =>
      if h : 0 < M.counters then
        (mul (var (.counter ⟨0, h⟩)) (var .outputZero), var .outputZero)
      else zeroEquation M
  | .outputPositiveTest =>
      if h : 0 < M.counters then
        (var .outputPositive,
          mul (mul (var .outputTest) (sub (var (.counter ⟨0, h⟩)) one)) (var .outputPositive))
      else zeroEquation M
  | .outputCommute β =>
      commute M (var .generator) (if β = 0 then var .outputZero else var .outputPositive)
  | .outputCounterCommute β =>
      if h : 0 < M.counters then
        commute M (var (.counter ⟨0, h⟩))
          (if β = 0 then var .outputZero else var .outputPositive)
      else zeroEquation M
  | .outputSupport l =>
      (var (.outputMap l), mul (mul (var .outputRegion) (var (.outputMap l))) (var .merge))
  | .outputMapCommute l => commute M (var .generator) (var (.outputMap l))
  | .outputMapCounter l =>
      if h : 0 < M.counters then commute M (var (.counter ⟨0, h⟩)) (var (.outputMap l))
      else zeroEquation M
  | .outputCover =>
      (var .merge, sumFin 32 fun l => mul (var (.outputRetraction l)) (var (.outputMap l)))

def equations : Fin (Fintype.card (Equation M.states M.counters)) → M.Word × M.Word :=
  fun j => M.system ((Fintype.equivFin _).symm j)

end Machine

end B0179
