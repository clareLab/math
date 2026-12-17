import B0001.Statements.PNP
import B0001.Statements.Search
import B0001.Statements.StackProg

namespace B0001.Statements.Levin

open Turing Computability B0001.Statements.Logic B0001.Statements.PNP

structure BinTM where
  tm : FinTM2
  eIn : tm.Γ tm.k₀ ≃ Bool
  eOut : tm.Γ tm.k₁ ≃ Bool

def BinTM.Outputs (M : BinTM) (x y : Word) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.eIn.symm) (some (y.map M.eOut.symm)) t)

def Sound (V : Word × Word → Bool) (U : BinTM) : Prop :=
  ∀ x y t, U.Outputs x y t → V (x, y) = true

def Complete (V : Word × Word → Bool) (U : BinTM) : Prop :=
  ∃ d : ℕ, ∀ M : BinTM, ∃ c : ℕ, ∀ (x w : Word) (t : ℕ), M.Outputs x w t → V (x, w) = true →
    ∃ (y : Word) (T : ℕ), T ≤ c * (t + x.length + 1) ^ d ∧ U.Outputs x y T

def UniversalSearcher (V : Word × Word → Bool) (U : BinTM) : Prop :=
  Sound V U ∧ Complete V U

/-- R0001 Levin's universal search on Mathlib multi-stack Turing machines: for every
  polynomial-time verifier there are a sound searcher and an exponent d such that for every
  machine M there is a constant c with which the searcher outputs an accepted witness within
  c(t+|x|+1)^d steps on every input x on which M outputs an accepted witness within t steps -/
def UniversalExists : Prop :=
  ∀ V : Word × Word → Bool, PolyTimeVerifier V → ∃ U : BinTM, UniversalSearcher V U

def asgOfWord (w : Word) (v : Var) : Bool := w.getD v false

noncomputable def satVerify (p : Word × Word) : Bool := by
  classical
  exact decide (∃ φ : CNF, encCNF φ = p.1 ∧ cnfHolds (asgOfWord p.2) φ)

def SatVerifyPoly : Prop :=
  PolyTimeVerifier satVerify

def PolyOnSat (U : BinTM) : Prop :=
  ∃ q : Polynomial ℕ, ∀ x, SATLang x → ∃ (y : Word) (T : ℕ), T ≤ q.eval x.length ∧ U.Outputs x y T

def SoundPolySearcher (U : BinTM) : Prop :=
  Sound satVerify U ∧ PolyOnSat U

/-- R0002 A Levin universal searcher for satisfiability runs in polynomial time on all
  satisfiable formulas if and only if P = NP -/
def UniversalPolyIff : Prop :=
  ∀ U : BinTM, UniversalSearcher satVerify U → (PolyOnSat U ↔ PEqNP)

def UniversalInvariant : Prop :=
  ∀ U U' : BinTM, UniversalSearcher satVerify U → UniversalSearcher satVerify U' →
    (PolyOnSat U ↔ PolyOnSat U')

def SoundPolySearcherIff : Prop :=
  PEqNP ↔ ∃ U : BinTM, SoundPolySearcher U

end B0001.Statements.Levin
