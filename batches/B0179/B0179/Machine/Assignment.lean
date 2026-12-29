module

public import B0179.Machine.Cell

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Multiplicity.Layout

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β} (A : d.Layout n)

def value (j : Fin M.counters) (i : Fin n) : ℕ :=
  match (A.read i).row with
  | .state _ => (M.config (M.initial m) (A.read i).time).2 j
  | _ => if j.val = 0 then (A.read i).time else 0

def tested (q : Fin M.states) (i : Fin n) : ℕ :=
  match M.test q with
  | some j => A.value j i
  | none => 0

def region (s : Fin 2) (q : Fin M.states) (i : Fin n) : Prop :=
  (A.read i).row = .state s ∧ (M.config (M.initial m) (A.read i).time).1 = q

def part (s : Fin 2) (q : Fin M.states) (b : Fin 2) (i : Fin n) : Prop :=
  A.region s q i ∧ (if A.tested q i = 0 then 0 else 1) = b

def row (r : Row) (i : Fin n) := (A.read i).row = r

def continuing (i : Fin n) := A.row .input i ∧ (A.read i).time < m

def positive (i : Fin n) := A.row .output i ∧ (A.read i).time ≠ 0

def inputTarget (s : Fin 32) (i : Fin n) : Cell :=
  ⟨.input, (A.read i).time + 1, 32 * (A.read i).offset + s.val⟩

def entryTarget (i : Fin n) : Cell := ⟨.state 0, 0, (A.read i).offset⟩

def primaryTarget (s : Fin 32) (i : Fin n) : Cell :=
  ⟨.state 0, (A.read i).time + 1, 32 * (A.read i).offset + s.val⟩

def sourceSide (s : Fin 64) : Fin 2 := if s.val < 32 then 1 else 0

def secondaryTarget (l : Label) (s : Fin 64) (i : Fin n) : Cell :=
  let j := (A.read i).time
  let k := (A.read i).offset
  ⟨.state 1, j + 1, if s.val < 32 then (if l = .halve then 16 else 32) * k + s.val
    else 32 * d.secondary j + 32 * k + (s.val - 32)⟩

def divideTarget (i : Fin n) : Cell :=
  ⟨.state 1, (A.read i).time + 1, (A.read i).offset / 32⟩

def divideMap (i : Fin n) : Fin 32 × Fin n :=
  (⟨(A.read i).offset % 32, by omega⟩, A.write (A.divideTarget i))

def mergeSource (s : Fin 2) : Fin n → Prop :=
  if s = 0 then A.positive else A.region 1 M.final

def mergeTarget (s : Fin 2) (i : Fin n) : Cell :=
  ⟨.merge, if s = 0 then (A.read i).time - 1 else m, (A.read i).offset⟩

def outputTarget (i : Fin n) : Cell := ⟨.output, (A.read i).time, (A.read i).offset / 32⟩

def outputMap (i : Fin n) : Fin 32 × Fin n :=
  (⟨(A.read i).offset % 32, by omega⟩, A.write (A.outputTarget i))

variable (F : Type u) [Field F]

def inputMatrix (s : Fin 32) :=
  injection F A.continuing (fun i => A.write (A.inputTarget s i))

def entryMatrix :=
  injection F (A.block .input m) (fun i => A.write (A.entryTarget i))

def primaryMatrix (q : Fin M.states) (b : Fin 2) (s : Fin 32) :=
  injection F (A.part 0 q b) (fun i => A.write (A.primaryTarget s i))

def secondaryMatrix (q : Fin M.states) (b : Fin 2) (s : Fin 64) :=
  if (M.edge q b).label = Label.divide then
    injection F (fun i => A.part 1 q b i ∧ (A.divideMap i).1.val = s.val)
      (fun i => (A.divideMap i).2)
  else
    injection F (A.part (sourceSide s) q b)
      (fun i => A.write (A.secondaryTarget (M.edge q b).label s i))

def mergeMatrix (s : Fin 2) :=
  injection F (A.mergeSource s) (fun i => A.write (A.mergeTarget s i))

def outputMatrix (s : Fin 32) :=
  injection F (fun i => A.row .merge i ∧ (A.outputMap i).1 = s) (fun i => (A.outputMap i).2)

def assignment (c : Binary.Clock n) : Letter M.states M.counters → RM F n n
  | .generator => constant F 2
  | .inverse => constant F 2⁻¹
  | .counter j => powers F (A.value j)
  | .clockRegion => 1
  | .clockZero => projection F c.upper
  | .clockPositive => projection F c.lower
  | .clockCounter => powers F c.exponent
  | .clockTest => testInverse F c.exponent
  | .clockStart s => c.startMap F s
  | .clockStartRetraction s => (c.startMap F s)ᵀ
  | .clockStep s => Binary.Clock.stepMap F s
  | .clockStepRetraction s => (Binary.Clock.stepMap F s)ᵀ
  | .inputRegion => projection F (A.row .input)
  | .inputContinue => projection F A.continuing
  | .inputStop => projection F (A.block .input m)
  | .inputStart => projection F (A.block .input 0)
  | .inputStep s => A.inputMatrix F s
  | .inputStepRetraction s => (A.inputMatrix F s)ᵀ
  | .entry => A.entryMatrix F
  | .entryRetraction => (A.entryMatrix F)ᵀ
  | .region s q => projection F (A.region s q)
  | .branch s q b => projection F (A.part s q b)
  | .test _ q => testInverse F (A.tested q)
  | .primaryMap q b s => A.primaryMatrix F q b s
  | .primaryRetraction q b s => (A.primaryMatrix F q b s)ᵀ
  | .secondaryMap q b s => A.secondaryMatrix F q b s
  | .secondaryRetraction q b s => (A.secondaryMatrix F q b s)ᵀ
  | .merge => projection F (A.row .merge)
  | .mergeMap s => A.mergeMatrix F s
  | .mergeRetraction s => (A.mergeMatrix F s)ᵀ
  | .outputRegion => projection F (A.row .output)
  | .outputZero => projection F (A.block .output 0)
  | .outputPositive => projection F A.positive
  | .outputTest =>
      if h : 0 < M.counters then testInverse F (A.value ⟨0, h⟩) else 0
  | .outputMap s => A.outputMatrix F s
  | .outputRetraction s => (A.outputMatrix F s)ᵀ

end Multiplicity.Layout

end B0179.Machine
