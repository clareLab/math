module

public import B0040.Statements.Lin

@[expose] public section

namespace B0064

open B0040

def chainIndex {P : FinPres} {w : Word P.n} (ι : CInst P w) : P.Letter × Fin 4 :=
  (ι.letter, ι.idx)

inductive BinaryGadget (P : FinPres) (w : Word P.n) where
  | chain (ι : CInst P w)
  | endpt (β : Bool) (k : Fin 2)
  deriving DecidableEq, Fintype

inductive BinaryVar (P : FinPres) (w : Word P.n) where
  | pref (x : PrefVar P w)
  | lc (xx : PrefVarPair P w)
  | chain (σ : Side) (c : P.Letter × Fin 4)
  | fx (ι : CInst P w)
  | lr (c c' : P.Letter × Fin 4)
  | endv (i : Fin 2)
  | mid (β : Bool)
  | endpt (β : Bool)
  | gadget (g : BinaryGadget P w) (i : Fin 8)
  deriving DecidableEq, Fintype

inductive BinaryRow (P : FinPres) (w : Word P.n) where
  | lc (xx : PrefVarPair P w)
  | rel (r : P.RelIdx w)
  | fx (ι : CInst P w)
  | lr (c c' : P.Letter × Fin 4)
  | gadget (g : BinaryGadget P w) (t : Fin 7)
  | final
  deriving DecidableEq, Fintype

def gadgetLetters {P : FinPres} {w : Word P.n} : BinaryGadget P w → Fin 3 → BinaryVar P w
  | .chain ι =>
      match ι.side with
      | .L => ![BinaryVar.chain .L (chainIndex ι), BinaryVar.pref ι.incoming,
          BinaryVar.pref ι.fixed]
      | .R => ![BinaryVar.pref ι.incoming, BinaryVar.chain .R (chainIndex ι),
          BinaryVar.pref ι.fixed]
  | .endpt β k =>
      if k.val = 0 then
        ![BinaryVar.endv 0, BinaryVar.pref ⟨0, 0, P.endPref w β⟩, BinaryVar.mid β]
      else ![BinaryVar.mid β, BinaryVar.endv 1, BinaryVar.endpt β]

def gadgetRow {P : FinPres} {w : Word P.n} (g : BinaryGadget P w) :
    Fin 7 → List (BinaryVar P w) :=
  ![[gadgetLetters g 0, BinaryVar.gadget g 0, BinaryVar.gadget g 2],
    [gadgetLetters g 1, BinaryVar.gadget g 1, BinaryVar.gadget g 3],
    [gadgetLetters g 0, BinaryVar.gadget g 1, BinaryVar.gadget g 4],
    [BinaryVar.gadget g 0, gadgetLetters g 1, BinaryVar.gadget g 5],
    [BinaryVar.gadget g 2, BinaryVar.gadget g 3, BinaryVar.gadget g 6],
    [BinaryVar.gadget g 4, BinaryVar.gadget g 5, BinaryVar.gadget g 7],
    [BinaryVar.gadget g 7, BinaryVar.gadget g 6, gadgetLetters g 2]]

namespace BinaryRow

variable {P : FinPres} {w : Word P.n}

def row : BinaryRow P w → List (BinaryVar P w × ZMod 2)
  | lc xx => [(BinaryVar.pref xx.1.1, 1), (BinaryVar.pref xx.1.2, 1), (BinaryVar.lc xx, 1)]
  | rel r => [(BinaryVar.pref ⟨0, 0, r.1⟩, 1), (BinaryVar.pref ⟨0, 0, P.nilPref w⟩, 1)]
  | fx ι => [(BinaryVar.chain ι.side (chainIndex ι), 1), (BinaryVar.pref ι.fixed, 1),
      (BinaryVar.fx ι, 1)]
  | lr c c' => [(BinaryVar.chain .L c, 1), (BinaryVar.chain .R c', 1), (BinaryVar.lr c c', 1)]
  | gadget g t => (gadgetRow g t).map fun v => (v, 1)
  | final => [(BinaryVar.endpt true, 1), (BinaryVar.endpt false, 1)]

def rhs : BinaryRow P w → ZMod 2
  | final => 1
  | _ => 0

end BinaryRow

def binarySystem (P : FinPres) (w : Word P.n) : LinSys 2 :=
  LinSys.ofRaw (BinaryVar P w) (BinaryRow P w) BinaryRow.row BinaryRow.rhs

def primeSystem : (p : ℕ) → (P : FinPres) → Word P.n → LinSys p
  | 2, P, w => binarySystem P w
  | p, P, w => reduce p P w

def consVar {V : Type} {r : ℕ} : LinCons V r → Fin 3 → V
  | .zero x, _ => x
  | .tri x y z _, k => ![x, y, z] k

def consPositions {V : Type} {r : ℕ} : LinCons V r → List (Fin 3)
  | .zero _ => [0]
  | .tri _ _ _ _ => [0, 1, 2]

inductive Aux {r : ℕ} (L : LinList r) where
  | occ (i : Fin L.cons.length) (k : Fin 3)
  | var (v : L.V)
  | root
  deriving DecidableEq, Fintype

inductive LiftVar {r p : ℕ} (L : LinList r) (S : LinSys p) where
  | var (v : L.V)
  | occ (i : Fin L.cons.length) (k : Fin 3)
  | aux (d : Aux L)
  | copy (d : Aux L) (v : S.V)
  | link (d : Aux L) (v : S.V)
  deriving DecidableEq, Fintype

inductive LiftRow {r p : ℕ} (L : LinList r) (S : LinSys p) where
  | cons (i : Fin L.cons.length)
  | occ (i : Fin L.cons.length) (k : Fin 3)
  | var (v : L.V)
  | root
  | copyPow (d : Aux L) (v : S.V)
  | auxPow (d : Aux L)
  | link (d : Aux L) (v : S.V)
  | copyRow (d : Aux L) (ρ : S.R)
  deriving DecidableEq, Fintype

def liftRow (m : ℕ) {r p : ℕ} {L : LinList r} {S : LinSys p} :
    LiftRow L S → List (LiftVar L S × ZMod m)
  | .cons i => (consPositions L.cons[i]).map fun k => (LiftVar.occ i k, 1)
  | .occ i k => [(LiftVar.occ i k, 1), (LiftVar.var (consVar L.cons[i] k), -1),
      (LiftVar.aux (.occ i k), -1)]
  | .var v => [(LiftVar.var v, (r : ZMod m)), (LiftVar.aux (.var v), -1)]
  | .root => [(LiftVar.aux .root, 1)]
  | .copyPow d v => [(LiftVar.copy d v, (p : ZMod m))]
  | .auxPow d => [(LiftVar.aux d, (p : ZMod m))]
  | .link d v => [(LiftVar.copy d v, 1), (LiftVar.aux d, 1), (LiftVar.link d v, -1)]
  | .copyRow d ρ => (S.row ρ).map (fun x => (LiftVar.copy d x.1, (x.2.val : ZMod m))) ++
      if S.rhs ρ = 0 then [] else [(LiftVar.aux d, -((S.rhs ρ).val : ZMod m))]

def liftRhs (m : ℕ) {r p : ℕ} {L : LinList r} {S : LinSys p} : LiftRow L S → ZMod m
  | .cons i => (L.cons[i].rhs : ZMod m)
  | .root => (r : ZMod m)
  | _ => 0

def liftSystem (m : ℕ) {r p : ℕ} (L : LinList r) (S : LinSys p) : LinSys m :=
  LinSys.ofRaw (LiftVar L S) (LiftRow L S) (liftRow m) (liftRhs m)

noncomputable def reduceLin (m : ℕ) (P : FinPres) (w : Word P.n) : LinList m :=
  if _h : 2 ≤ m / m.minFac then
    linOf m (liftSystem m (reduceLin (m / m.minFac) P w) (primeSystem m.minFac P w))
  else linOf m (primeSystem m P w)
termination_by m
decreasing_by
  have h0 : m ≠ 0 := by
    rintro rfl
    simp at _h
  have h1 : m ≠ 1 := by
    rintro rfl
    simp at _h
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (Nat.minFac_prime h1).one_lt

namespace Statements

/-- R0135 Lists of constraints x = 0 and x + y + z = c modulo m, for every m ≥ 2, in whose solution
  groups the central generator J is trivial or has order m according as a word of a finitely
  presented group is trivial or not: for every integer m ≥ 2, the map reduceLin m defined in the
  batch's Statements directory sends a finite presentation of a group Π, together with a word w, to
  a list of constraints over ℤ/m, each of the form x = 0 or x + y + z = c with variables x, y, z,
  not necessarily distinct, and c in ℤ/m, such that, for the central generator J of the solution
  group Γ_m(A, b) of the system Ax = b modulo m given by the list read over ℤ with one row for each
  constraint, the numbers of occurrences of the variables as coefficients and right-hand sides in
  {0, …, m − 1}: J = 1 if w = 1 in Π, and J has order m if w ≠ 1 in Π; if w has nontrivial image in
  some finite quotient of Π, then the image of J has order m in some finite quotient of Γ_m(A, b)
  and in some finite-dimensional unitary representation of Γ_m(A, b), and otherwise J has trivial
  image in every finite quotient and in every finite-dimensional unitary representation of Γ_m(A,
  b); and the list, read as a linear system over ℤ/m, has an operator solution if and only if w ≠ 1
  in Π, and a finite-dimensional operator solution if and only if w has nontrivial image in some
  finite quotient of Π -/
def ReductionEveryModulus : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (P : FinPres) (w : Word P.n),
    (P.word w = 1 →
      IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB = 1) ∧
    (P.word w ≠ 1 →
      orderOf (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) = m) ∧
    (NontrivialInFiniteQuotient (P.word w) → ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →* F),
        orderOf (φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB)) = m) ∧
    (NontrivialInFiniteQuotient (P.word w) → ∃ (d : ℕ)
      (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →*
        Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB)) = m) ∧
    (¬ NontrivialInFiniteQuotient (P.word w) → ∀ (F : Type) [Group F] [Finite F]
      (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →* F),
        φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) = 1) ∧
    (¬ NontrivialInFiniteQuotient (P.word w) → ∀ (d : ℕ)
      (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →*
        Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) = 1) ∧
    ((reduceLin m P w).HasOpSol ↔ P.word w ≠ 1) ∧
    ((reduceLin m P w).HasFinOpSol ↔ NontrivialInFiniteQuotient (P.word w))

/-- R0136 Linear systems over ℤ whose central generator J has order m in the solution group and
  trivial image in every finite-dimensional unitary representation, for every m ≥ 2: for every
  integer m ≥ 2 there are an integer matrix A and an integer vector b such that the central
  generator J of the solution group Γ_m(A, b) of the system Ax = b modulo m has order m in Γ_m(A,
  b), while φ(J) = 1 for every finite-dimensional unitary representation φ of Γ_m(A, b); one such
  system is the list of constraints that the map reduceLin m defined in the batch's Statements
  directory assigns to the presentation ⟨a, t | t a a t⁻¹ a⁻¹ a⁻¹ a⁻¹⟩ of the Baumslag–Solitar group
  BS(2, 3) and the word w = t a t⁻¹ a t a⁻¹ t⁻¹ a⁻¹, read as a system over ℤ with one row for each
  constraint, the numbers of occurrences of the variables as coefficients and right-hand sides in
  {0, …, m − 1} -/
def SeparatingSystemsEveryModulus : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∃ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ),
      orderOf (IntSys.J m A b) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m A b →* Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J m A b) = 1) ∧
  (∀ m : ℕ, 2 ≤ m →
      orderOf (IntSys.J m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB →*
          Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB) = 1)

end Statements

end B0064
