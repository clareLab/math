module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0045.Statements

open Finset

noncomputable section

def profile {I G : Type} [AddCommGroup G] (p : ℕ) (H : I → AddSubgroup G) (s : Finset I) : ℝ :=
  (Real.log (Nat.card G) - Real.log (Nat.card ↥(s.inf H))) / Real.log p

def nsmulRange {M : Type*} [AddCommGroup M] (m : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (α := M) m).range

def nsmulKernel {M : Type*} [AddCommGroup M] (m : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (α := M) m).ker

def rankDefect {L I : Type*} [SemilatticeSup L] [OrderBot L] [Fintype I] [DecidableEq I]
    (h : L → ℝ) (A D : I → L) (G X : L) (a l : I) : ℝ :=
  let cond := fun u v => h (u ⊔ v) - h v
  let mutualInfo := fun u v => h u + h v - h (u ⊔ v)
  let rest := fun i => (univ.erase i).sup A
  let sumD := univ.sup D
  cond G (X ⊔ A l) - (cond G (X ⊔ A l ⊔ A a) +
    (cond X (rest l) + cond X (A l) - h X + mutualInfo (rest l) (A l)) + cond X sumD +
    (cond G X + cond X sumD - cond G sumD) +
    ∑ i, (mutualInfo (A i) (rest i) + mutualInfo G (rest i) + cond (D i) (rest i) +
      cond (D i) (G ⊔ A i) + cond G (D i ⊔ A i)))

def finsetRankDefect {I : Type*} [Fintype I] [DecidableEq I] (g : Finset (I ⊕ I ⊕ Fin 2) → ℝ)
    (a l : I) : ℝ :=
  rankDefect g (fun i => {Sum.inl i}) (fun i => {Sum.inr (Sum.inl i)}) {Sum.inr (Sum.inr 0)}
    {Sum.inr (Sum.inr 1)} a l

variable {M I : Type*} [AddCommGroup M] [Fintype I] [DecidableEq I]

def totalSum : (I → M) →+ M := ∑ j, Pi.evalAddMonoidHom (fun _ => M) j

def omittedSum (i : I) : (I → M) →+ M := ∑ j ∈ univ.erase i, Pi.evalAddMonoidHom (fun _ => M) j

def differenceMap (k : ℕ) (a l : I) : (I → M) →+ (I → M) × M :=
  (AddMonoidHom.pi fun i => if i = l then 0 else
    Pi.evalAddMonoidHom (fun _ => M) i - Pi.evalAddMonoidHom (fun _ => M) a).prod
    (k • Pi.evalAddMonoidHom (fun _ => M) l)

def kernelFamily (k : ℕ) (a l : I) : I ⊕ I ⊕ Fin 2 → AddSubgroup (I → M) :=
  Sum.elim (fun i => (Pi.evalAddMonoidHom (fun _ => M) i).ker)
    (Sum.elim (fun i => (omittedSum i).ker) ![totalSum.ker, (differenceMap k a l).ker])

end

/-- R0101 The linear rank inequalities of R0051 attain defect log₂|kM ∩ M[k]| on finite abelian
  groups and fail on Z/k²: for every finite abelian group M, every k, every finite set I of size
  k + 1 and all a ≠ l in I, let h(S) = log₂[M^I : ∩_{L∈S} ker L] for sets S of the homomorphisms
  A_i(x) = x_i, D_i(x) = Σ_{j≠i} x_j, G(x) = Σ_j x_j and X(x) = ((x_i − x_a)_{i≠l}, k·x_l) on M^I;
  then the left side minus the right side of the inequality of R0051 for I, a and l, with h in place
  of d and unions in place of sums, is log₂|kM ∩ M[k]|, where M[k] is the k-torsion subgroup; for
  M = Z/k² and k ≥ 2 it is log₂ k > 0 -/
def AbelianFamilyViolation : Prop :=
  (∀ (M I : Type) [AddCommGroup M] [Finite M] [Fintype I] [DecidableEq I] (k : ℕ),
    Fintype.card I = k + 1 → ∀ a l : I, a ≠ l →
      finsetRankDefect (profile 2 (kernelFamily (M := M) k a l)) a l =
        Real.logb 2 (Nat.card ↥(nsmulRange (M := M) k ⊓ nsmulKernel k))) ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (k : ℕ), 2 ≤ k → Fintype.card I = k + 1 →
      ∀ a l : I, a ≠ l →
        finsetRankDefect (profile 2 (kernelFamily (M := ZMod (k ^ 2)) k a l)) a l = Real.logb 2 k ∧
          0 < Real.logb 2 k

end B0045.Statements
