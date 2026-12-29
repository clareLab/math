module

public import B0041.Statements.Main
public import B0180.Cover.AssembleGrid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Statements

noncomputable section

def ValidConstant (d C : ℕ) : Prop :=
  ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)), ∃ t : Fin d → Equiv.Perm (Fin n),
    PairwiseCommuting t ∧ changeCount s t ^ d ≤ C * n ^ (d - 1) * defectCount s

def errorExponent (d : ℕ) : ℕ :=
  (12 * d ^ 6 + 45 * d ^ 5 + 89 * d ^ 4 + 88 * d ^ 3 + 42 * d ^ 2 + 6 * d + 4) / 2

def orbitFactor (d : ℕ) : ℕ :=
  d.choose 2 * (2 * (2 ^ d * (1 + 2 ^ ((d + 1) ^ 2))) + 1) ^ d

def signedDefectCount {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X) : ℕ :=
  Nat.card {x : X // IsDefect s x}

def CorrectionEstimates {X : Type*} {d : ℕ} (s t : Fin d → Equiv.Perm X) (n : ℕ) : Prop :=
  (changeCount s t ^ d ≤ cDGrid d * n ^ (d - 1) * defectCount s ∧
    changeCount s t ^ d ≤ (2 * cCGrid d) ^ d * n ^ (d - 1) * signedDefectCount s) ∧
  ∀ x : X,
    defectCount s * Nat.card (MulAction.orbit (Subgroup.closure (Set.range t)) x) ≤
      d.choose 2 * (2 * c0B d + 1) ^ d * n ∧
    signedDefectCount s * Nat.card (MulAction.orbit (Subgroup.closure (Set.range t)) x) ≤
      (2 * c0B d + 1) ^ d * n

/-- R0460 Simultaneous error and orbit bounds for the commuting permutations in R0094: for d ≥ 2,
  every d-tuple s of permutations of a finite n-element set admits a pairwise commuting d-tuple t on
  the same set with E^d ≤ A_d n^{d−1} D, E^d ≤ (A_d/4) n^{d−1} B, D|O| ≤ binom(d,2)L_d n and B|O| ≤
  L_d n for every orbit O of ⟨t_0, …, t_{d−1}⟩, where E = Σ_i |supp(s_i⁻¹t_i)|, D = Σ_{i<j}
  |supp([s_i,s_j])| and B counts points where some s_i^a and s_j^b with i < j and a, b ∈ {−1, 1}
  fail to commute. The recursive coefficient A_d = cDGrid(d) satisfies A_d ≤ 2^{6d⁶ + (45d⁵ +
  89d⁴)/2 + 44d³ + 21d² + 3d + 2}, and L_d = (2^{d+1}(1 + τ_d) + 1)^d with τ₀ = 1 and τ_{k+1} =
  2^{k+1} + 2^{k+2}τ_k. For d = 2, A₂ ≤ 2^1312 and L₂ = 180625 -/
def CommutingCorrectionBounds : Prop :=
  (∀ d : ℕ, 2 ≤ d → cDGrid d ≤ 2 ^ errorExponent d) ∧
  cDGrid 2 ≤ 2 ^ 1312 ∧ (2 * c0B 2 + 1) ^ 2 = 180625 ∧
  ∀ (d : ℕ), 2 ≤ d → ∀ (X : Type) [Fintype X] (s : Fin d → Equiv.Perm X),
    ∃ t : Fin d → Equiv.Perm X, PairwiseCommuting t ∧ CorrectionEstimates s t (Fintype.card X)

/-- R0461 Lower bounds for the constant in R0094: call C ∈ ℕ valid for d ∈ ℕ if for every n ∈ ℕ and
  every d-tuple s of permutations of {0, …, n−1} there is a pairwise commuting d-tuple t on the same
  set with E^d ≤ C n^{d−1} D, with E and D as in R0460 and truncated subtraction in natural
  exponents. For all d, m, C ∈ ℕ with 2m ≤ d and C valid for d, (2m)^d ≤ C·3^{d−1}·3m². For all d,
  q, u, C ∈ ℕ with u ≤ q, 2^q ≤ u! and C valid for d, (q!⌊d/q!⌋(1 − 2^q/u!)(q − u + 1))^d ≤ C q^d
  binom(d,2). For every ε ∈ (0,1) there is an integer d₀ ≥ 2 such that for every d ≥ d₀ and every C
  valid for d, ((1 − ε)d)^d ≤ C -/
def CommutingCorrectionConstantLower : Prop :=
  (∀ d m C : ℕ, 2 * m ≤ d → ValidConstant d C →
    (2 * m) ^ d ≤ C * 3 ^ (d - 1) * (3 * m ^ 2)) ∧
  (∀ d q u C : ℕ, u ≤ q → 2 ^ q ≤ u.factorial →
    ValidConstant d C →
    ((q.factorial : ℝ) * (d / q.factorial : ℕ) * (1 - 2 ^ q / u.factorial) *
      ((q : ℝ) - u + 1)) ^ d ≤ C * q ^ d * d.choose 2) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d C : ℕ, d₀ ≤ d → ValidConstant d C →
    ((1 - ε) * d) ^ d ≤ C)

namespace WordRam

inductive Operation
  | add | sub | mul | div | mod | lt | eq

inductive Instruction
  | const (a : Fin 16) (v : ℤ)
  | mov (a b : Fin 16)
  | load (a b : Fin 16)
  | store (a b : Fin 16)
  | op (o : Operation) (a b e : Fin 16)
  | jmp (k : ℕ)
  | jnz (a : Fin 16) (k : ℕ)
  | halt

inductive Status
  | run | halt | fault

structure Configuration where
  pc : ℕ
  registers : Fin 16 → ℤ
  memory : ℕ → ℤ
  status : Status

def Operation.eval : Operation → ℤ → ℤ → Option ℤ
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x / y)
  | .mod, x, y => if y = 0 then none else some (x % y)
  | .lt, x, y => some (if x < y then 1 else 0)
  | .eq, x, y => some (if x = y then 1 else 0)

def Configuration.fault (c : Configuration) : Configuration := { c with status := .fault }

def Configuration.setRegister (w : ℕ) (c : Configuration) (a : Fin 16) (v : ℤ) :
    Configuration :=
  if |v| < 2 ^ (w - 1) then
    { c with registers := Function.update c.registers a v, pc := c.pc + 1 }
  else c.fault

def step (w : ℕ) (P : List Instruction) (c : Configuration) : Configuration :=
  match c.status with
  | .run =>
    match P[c.pc]? with
    | some (.const a v) => c.setRegister w a v
    | some (.mov a b) => c.setRegister w a (c.registers b)
    | some (.load a b) =>
      if 0 ≤ c.registers b then c.setRegister w a (c.memory (c.registers b).toNat) else c.fault
    | some (.store a b) =>
      if 0 ≤ c.registers a then
        { c with
          memory := Function.update c.memory (c.registers a).toNat (c.registers b)
          pc := c.pc + 1 }
      else c.fault
    | some (.op o a b e) =>
      match o.eval (c.registers b) (c.registers e) with
      | some v => c.setRegister w a v
      | none => c.fault
    | some (.jmp k) => { c with pc := k }
    | some (.jnz a k) => { c with pc := if c.registers a = 0 then c.pc + 1 else k }
    | some .halt => { c with status := .halt }
    | none => c.fault
  | _ => c

def run (w : ℕ) (P : List Instruction) (k : ℕ) (c : Configuration) : Configuration :=
  (step w P)^[k] c

end WordRam

def CorrectionProgram (width : ℕ → ℕ) : Prop :=
  ∃ P : List WordRam.Instruction, ∀ d : ℕ, 2 ≤ d → ∃ T : ℕ,
    ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)) (w : ℕ) (c : WordRam.Configuration),
      width d * (Nat.log 2 (n + 2) + 1) ≤ w → c.pc = 0 → c.status = WordRam.Status.run →
      c.memory 0 = d → c.memory 1 = n →
      (∀ i x, c.memory (2 + i.1 * n + x.1) = ((s i x).1 : ℤ)) →
      (∀ a, 2 + d * n ≤ a → c.memory a = 0) →
      ∃ k ≤ T * (n + 1) ^ 3, (WordRam.run w P k c).status = WordRam.Status.halt ∧
        ∃ t : Fin d → Equiv.Perm (Fin n),
          (∀ i x, (WordRam.run w P k c).memory (2 + d * n + i.1 * n + x.1) = ((t i x).1 : ℤ)) ∧
          PairwiseCommuting t ∧ CorrectionEstimates s t n

/-- R0462 A uniform cubic-time algorithm for the commuting correction in R0094: there is a word-RAM
  program such that for every d ≥ 2 there is T ∈ ℕ such that for every n ∈ ℕ, every d-tuple s of
  permutations of {0, …, n−1} and every word length w ≥ (2^{11d+1} + 3d + 522)(⌊log₂(n + 2)⌋ + 1),
  starting at instruction 0 with arbitrary registers, d, n, s_i(x) in cells 0, 1, 2 + in + x and all
  other cells zero, it halts within T(n + 1)^3 steps with t_i(x) in cells 2 + dn + in + x for a
  pairwise commuting d-tuple t as in R0460 (0 ≤ i < d, 0 ≤ x < n). The machine has 16 integer
  registers with unrestricted initial values and integer memory indexed by ℕ. Its instructions are
  indirect loads and stores, integer constants, moves, addition, subtraction, multiplication,
  Euclidean division and remainder, comparisons < and = returning 1 for true and 0 for false, direct
  jumps (unconditional or on nonzero) and halt. Invalid instruction fetches, negative addresses,
  division or remainder by zero and register writes of magnitude ≥ 2^{w−1} cause a fault -/
def CommutingCorrectionPolyTime : Prop :=
  CorrectionProgram (fun d => 2 ^ (d * 11 + 1) + 3 * d + 522)

end

end B0180.Statements
