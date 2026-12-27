module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace B0074.Statements

universe u v w

def UnitarySolution (m : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ) (d : ℕ)
    (X : Fin c → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  (∀ j, X j ^ m = 1) ∧ (∀ i j l, A i j ≠ 0 → A i l ≠ 0 → Commute (X j) (X l)) ∧
    ∀ i, ((((List.finRange c).map fun j => X j ^ A i j).prod : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) = Complex.exp (2 * Real.pi * Complex.I * b i / m) • 1

def incidence {n k : ℕ} (t h : Fin k → Fin n) : Matrix (Fin n) (Fin k) ℤ :=
  Matrix.of fun v e => (if h e = v then 1 else 0) - (if t e = v then 1 else 0)

def IsSimple {n k : ℕ} (t h : Fin k → Fin n) : Prop :=
  (∀ e, t e ≠ h e) ∧ ∀ e f, (t e = t f ∧ h e = h f ∨ t e = h f ∧ h e = t f) → e = f

def Adjacent {n k : ℕ} (t h : Fin k → Fin n) (u v : Fin n) : Prop :=
  ∃ e, t e = u ∧ h e = v ∨ t e = v ∧ h e = u

def TriangleFree {n k : ℕ} (t h : Fin k → Fin n) : Prop :=
  ∀ u v w, Adjacent t h u v → Adjacent t h v w → Adjacent t h w u → False

def degree {n k : ℕ} (t h : Fin k → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => t e = v ∨ h e = v).card

def prismTail {n k : ℕ} (t : Fin k → Fin n) : Fin (k + k + n) → Fin (n + n) :=
  Fin.append (Fin.append (fun e => Fin.castAdd n (t e)) fun e => Fin.natAdd n (t e))
    (Fin.castAdd n)

def prismHead {n k : ℕ} (h : Fin k → Fin n) : Fin (k + k + n) → Fin (n + n) :=
  Fin.append (Fin.append (fun e => Fin.castAdd n (h e)) fun e => Fin.natAdd n (h e))
    (Fin.natAdd n)

def prismIncidence {n k : ℕ} (t h : Fin k → Fin n) (σ : Fin (k + k + n) → Bool) :
    Matrix (Fin (n + n)) (Fin (k + k + n)) ℤ :=
  incidence (fun e => if σ e then prismHead h e else prismTail t e)
    (fun e => if σ e then prismTail t e else prismHead h e)

def petersenTail : Fin 15 → Fin 10 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 5, 6]

def petersenHead : Fin 15 → Fin 10 := ![7, 8, 9, 5, 6, 9, 4, 6, 8, 4, 5, 7, 9, 8, 7]

/-- R0158 Incidence systems of prisms over triangle-free graphs of minimum degree at least 3 have
  finite-dimensional operator solutions modulo every m ≥ 2: for every triangle-free graph B of
  minimum degree at least 3, every orientation of the prism B □ K₂, every m ≥ 2 and every integer
  vector b indexed by the vertices of the prism, with I the incidence matrix of the oriented prism,
  the system Ix = b has a finite-dimensional operator solution modulo m -/
def PrismOperatorSolutions : Prop :=
  ∀ (n k : ℕ) (t h : Fin k → Fin n), IsSimple t h → TriangleFree t h →
    (∀ v, 3 ≤ degree t h v) → ∀ (σ : Fin (k + k + n) → Bool) (m : ℕ), 2 ≤ m →
      ∀ b : Fin (n + n) → ℤ, ∃ d, 0 < d ∧ ∃ X, UnitarySolution m (prismIncidence t h σ) b d X

/-- R0159 Incidence systems of the prism over the Petersen graph have finite-dimensional operator
  solutions modulo every m ≥ 2 and no classical solution modulo m unless m divides the sum of the
  right-hand sides: for every orientation of the prism P □ K₂ over the Petersen graph P, every m ≥ 2
  and every integer vector b indexed by the vertices of the prism, with I the incidence matrix of
  the oriented prism, the system Ix = b has no solution in (ℤ/m)^40 when m does not divide
  Σ_v b(v), and Ix = b has a finite-dimensional operator solution modulo m -/
def PetersenPrismOperatorSolutions : Prop :=
  ∀ (σ : Fin (15 + 15 + 10) → Bool) (m : ℕ), 2 ≤ m → ∀ b : Fin (10 + 10) → ℤ,
    (¬ (m : ℤ) ∣ ∑ v, b v → ¬ ∃ x : Fin (15 + 15 + 10) → ZMod m,
        ∀ v, ∑ e, (prismIncidence petersenTail petersenHead σ v e : ZMod m) * x e = b v) ∧
      ∃ d, 0 < d ∧ ∃ X, UnitarySolution m (prismIncidence petersenTail petersenHead σ) b d X

/-- R0160 Near-additive maps from the integers to linear maps over any field are within rank 76·r of
  additive maps: for every field k, all vector spaces L and M over k, every natural number r and
  every map f from ℤ to the k-linear maps L → M with rank(f(a + b) − f(a) − f(b)) ≤ r for all
  integers a and b, rank(f(j) − j·f(1)) ≤ 76·r for every integer j -/
def NearAdditiveIntegers : Prop :=
  ∀ (k : Type u) [Field k] (L : Type v) [AddCommGroup L] [Module k L]
    (M : Type w) [AddCommGroup M] [Module k M] (r : ℕ) (f : ℤ → L →ₗ[k] M),
    (∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) →
      ∀ j : ℤ, (f j - j • f 1).rank ≤ ((76 * r : ℕ) : Cardinal)

end B0074.Statements
