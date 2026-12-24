module

public import B0016.Poly.RegArith

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd

inductive Register
  | length | parity | pending | index | failure | nonempty | clauses | code | zero | error
  | rows | columns | outer | inner | found | equal | scratch | entry | element
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.length, .parity, .pending, .index, .failure, .nonempty, .clauses, .code, .zero, .error,
      .rows, .columns, .outer, .inner, .found, .equal, .scratch, .entry, .element},
    fun x => by cases x <;> simp⟩

inductive Store
  | stack | flat | current | buffer
  deriving DecidableEq

instance : Fintype Store :=
  ⟨{.stack, .flat, .current, .buffer}, fun x => by cases x <;> simp⟩

abbrev Program : Type := Cmd Register Store

theorem St_eq {s t : St Register Store} (h1 : ∀ r, s.regs r = t.regs r)
    (h2 : ∀ q, s.lists q = t.lists q) (h3 : s.inp = t.inp) (h4 : s.outr = t.outr) : s = t :=
  St.ext (funext h1) (funext h2) h3 h4

theorem encNats_cons_length (n : ℕ) (l : List ℕ) :
    (B0016.Statements.encNats (n :: l)).length = (B0016.Statements.encNats l).length + n + 1 := by
  simp only [encNats_cons, u, List.length_append, List.length_replicate, List.length_cons]
  omega

def bitValue (b : Bool) : ℕ := if b then 1 else 0

def literalCmd (offset : ℕ) : Program :=
  .seq (mov .code .index) (.seq (.add .code .index) (.seq (.addC .code offset)
    (.seq (.push .stack .code) (.seq (.clr .code) (.seq (.clr .index) (setC .nonempty 1))))))

def pairCmd : Bool → Bool → Program
  | true, true => .addC .index 1
  | true, false => literalCmd 1
  | false, true => literalCmd 2
  | false, false => .ifZ .index
      (.seq (.push .stack .zero) (.seq (.addC .clauses 1) (.clr .nonempty))) (setC .failure 1)

def bitCmd (b : Bool) : Program :=
  .seq (.addC .length 1) (.ifZ .parity
    (.seq (setC .parity 1) (setC .pending (bitValue b)))
    (.seq (.clr .parity) (.seq (.ifZ .pending (pairCmd false b) (pairCmd true b))
      (.clr .pending))))

def scanCmd : Program := .eachBit (bitCmd false) (bitCmd true)

def errorCmd : Program :=
  .seq (mov .error .failure) (.seq (.add .error .parity) (.seq (.add .error .index)
    (.add .error .nonempty)))

def variableCmd : Program :=
  .seq (.push .flat .zero) (.seq (.push .flat .code) (.seq (.subC .code 1)
    (.seq (.push .flat .code) (.subC .code 1))))

def matchCmd : Program :=
  .seq (cmpEq .equal .element .code .scratch 1 0) (.seq (.add .found .equal) (.clr .equal))

def memberCmd : Program :=
  .seq (setL .current .buffer) (.seq (.each .element .buffer matchCmd)
    (.seq (.clr .element) (.seq (.ifZ .found (.emit [false]) (.emit [true])) (.clr .found))))

def columnCmd : Program := .seq memberCmd (.addC .code 1)

def rowCmd : Program :=
  .seq (setC .code 1) (.seq (mov .inner .columns)
    (.seq (.rep .inner columnCmd) (.seq (.clr .code) (.wipe .current))))

def entryCmd : Program := .ifZ .entry rowCmd (.push .current .entry)

def headerCmd : Program :=
  .seq (mov .rows .length) (.seq (.add .rows .clauses) (.seq (.put .rows) (.seq (.emit [false])
    (.seq (mov .columns .length) (.seq (.add .columns .length) (.seq (.put .columns)
      (.seq (.emit [false]) (.seq (.put .length) (.emit [false, false])))))))))

def patternCmd : Program :=
  .seq (revL .stack .flat .buffer .code) (.seq (mov .code .length) (.seq (.add .code .length)
    (.seq (mov .outer .length) (.seq (.rep .outer variableCmd) (.seq headerCmd
      (.seq (.each .entry .flat entryCmd) (.clr .entry)))))))

def reductionCmd : Program :=
  .seq scanCmd (.seq errorCmd (.ifZ .error patternCmd (.emit [true, false, false, false, false])))

theorem reductionCmd_WF : WF reductionCmd := by
  simp [reductionCmd, scanCmd, errorCmd, patternCmd, headerCmd, entryCmd, rowCmd, columnCmd,
    memberCmd, matchCmd, variableCmd, bitCmd, pairCmd, literalCmd, revL, setL, rev, cmpEq, cmpLe,
    minus, mov, setC, WF, touches, touchesL, rdInp]

end B0104
