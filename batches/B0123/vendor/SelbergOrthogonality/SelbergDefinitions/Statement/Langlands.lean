module

public import SelbergDefinitions.Statement.Main
public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

inductive WeilBlock where
  | one (t : ℂ) (e : Bool)
  | two (k : ℕ) (t : ℂ)

namespace WeilBlock

def dim : WeilBlock → ℕ
  | one _ _ => 1
  | two _ _ => 2

def exponent : WeilBlock → ℂ
  | one t _ => t
  | two _ t => t

def dual : WeilBlock → WeilBlock
  | one t e => one (-t) e
  | two k t => two k (-t)

def twistBy (u : ℂ) (f : Bool) : WeilBlock → WeilBlock
  | one t e => one (t + u) (xor e f)
  | two k t => two k (t + u)

def lFactor : WeilBlock → ℂ → ℂ
  | one t e, s => Complex.Gammaℝ (s + t + e.toNat)
  | two k t, s => Complex.Gammaℂ (s + t + ((k : ℂ) - 1) / 2)

def weights : WeilBlock → List ℂ
  | one t _ => [t]
  | two k t => [t + ((k : ℂ) - 1) / 2, t - ((k : ℂ) - 1) / 2]

def detExponent : WeilBlock → ℂ
  | one t _ => t
  | two _ t => 2 * t

def detSign : WeilBlock → ℕ
  | one _ e => e.toNat
  | two k _ => k

def RegularAtOne : WeilBlock → Prop
  | one t e => ∀ m : ℕ, 1 + t + e.toNat ≠ -(2 * m : ℂ)
  | two k t => ∀ m : ℕ, 1 + t + ((k : ℂ) - 1) / 2 ≠ -(m : ℂ)

def twoOrSplit (k : ℕ) (t : ℂ) : List WeilBlock :=
  if k = 1 then [one t false, one t true] else [two k t]

def tensor : WeilBlock → WeilBlock → List WeilBlock
  | one t e, one u f => [one (t + u) (xor e f)]
  | one t _, two k u => [two k (t + u)]
  | two k t, one u _ => [two k (t + u)]
  | two k t, two l u => twoOrSplit (k + l - 1) (t + u) ++ twoOrSplit (max k l - min k l + 1) (t + u)

end WeilBlock

structure LParam where
  satake : ℕ → Multiset ℂ
  arch : List WeilBlock

namespace LParam

def WellFormed (P : LParam) (d : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → Multiset.card (P.satake p) = d) ∧ (P.arch.map WeilBlock.dim).sum = d ∧
    ∀ (k : ℕ) (t : ℂ), WeilBlock.two k t ∈ P.arch → 2 ≤ k

def SelfDual (P : LParam) : Prop :=
  (∀ p : ℕ, p.Prime → (P.satake p).map (·⁻¹) = P.satake p) ∧ (P.arch.map WeilBlock.dual).Perm P.arch

def TrivialCentral (P : LParam) : Prop :=
  (∀ p : ℕ, p.Prime → (P.satake p).prod = 1) ∧ (P.arch.map WeilBlock.detExponent).sum = 0 ∧
    (P.arch.map WeilBlock.detSign).sum % 2 = 0

def Tempered (P : LParam) : Prop :=
  (∀ p : ℕ, p.Prime → ∀ a ∈ P.satake p, ‖a‖ = 1) ∧ ∀ b ∈ P.arch, b.exponent.re = 0

def LocallyGeneric (P : LParam) : Prop :=
  (∀ p : ℕ, p.Prime → ∀ a ∈ P.satake p, ∀ b ∈ P.satake p, a ≠ p * b) ∧
    ∀ b₁ ∈ P.arch, ∀ b₂ ∈ P.arch, ∀ c ∈ WeilBlock.tensor b₁ b₂.dual, c.RegularAtOne

def RegularAlgebraic (P : LParam) (d : ℕ) : Prop :=
  (P.arch.flatMap WeilBlock.weights).Nodup ∧
    ∀ w ∈ P.arch.flatMap WeilBlock.weights, ∃ m : ℤ, w = ((d : ℂ) - 1) / 2 + m

def localFactor (S : Multiset ℂ) : PowerSeries ℂ :=
  ((S.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod)⁻¹

def finiteL (P : LParam) : Coeff := eulerCoeff fun p => localFactor (P.satake p)

def RepProps (P : LParam) (d : ℕ) : Prop :=
  P.WellFormed d ∧ P.SelfDual ∧ P.TrivialCentral ∧ P.Tempered ∧ P.LocallyGeneric ∧
    P.RegularAlgebraic d

end LParam

def ConjChar (χ χ' : PrimChar) : Prop := χ'.q = χ.q ∧ ∀ n : ℕ, χ'.χ n = conj (χ.χ n)

def satakeOf {d : ℕ} (α : ℕ → Fin d → ℂ) (p : ℕ) : Multiset ℂ := univ.val.map (α p)

def RHConclusion (d L : ℕ) (X : PrimChar → Prop) : Prop :=
  ∃ (F : Coeff) (α : ℕ → Fin d → ℂ), PrimitiveFunction F ∧ IsEntire F ∧ HasDegree F d ∧
    RealCoeff F ∧ UnitEuler d F α ∧
    (∀ χ : PrimChar, X χ → PrimitiveFunction (twist F χ) ∧ IsEntire (twist F χ) ∧
      Summable (fun p : Nat.Primes => ‖twist F χ p‖ ^ 2 / (p : ℝ)) ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ F Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
        ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) ∧
    ¬ NearlyAutomorphic (satakeOf α)

def RHTheorem : Prop :=
  (∀ d : ℕ, 5 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → RHConclusion d L fun χ => χ.q = 1) ∧
  (∀ d : ℕ, 9 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → RHConclusion d L fun _ => True)

def archTwists (d L : ℕ) : List WeilBlock :=
  (List.range' 1 (d / 2)).map (fun j => WeilBlock.two (weightK d L j) 0) ++
    if d % 2 = 1 then [WeilBlock.one 0 (d / 2 % 2 == 1)] else []

def TwistsData : Prop :=
  ∀ d : ℕ, 11 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ P : Bool → LParam,
    (∀ i, (P i).RepProps d ∧ (P i).arch = archTwists d L ∧
      (∀ p : ℕ, p.Prime → ((P i).satake p).Nodup) ∧
      ¬ NearlyAutomorphic (P i).satake) ∧
    ∀ χ : PrimChar, twist (P true).finiteL χ ≠ twist (P false).finiteL χ ∧
      (∀ i, PrimitiveFunction (twist (P i).finiteL χ) ∧ IsEntire (twist (P i).finiteL χ) ∧
        ∃ Λ : ℂ → ℂ, TwistCompletion d L χ (P i).finiteL Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
          ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2) ∧
      ∀ i j, SumAsymp (twist (P i).finiteL χ) (twist (P j).finiteL χ) 1 loglog

end Selberg
