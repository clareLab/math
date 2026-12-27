module

public import SelbergDefinitions.Induction.ArchInduced
public import SelbergDefinitions.Induction.TensorRep
public import SelbergDefinitions.Statement.GenuineDefs

@[expose] public section

noncomputable section
open Filter Finset

namespace Selberg
open Matrix Induction

def AdmissibleRepresentation.RealizesParameters {n : ℕ} (π : AdmissibleRepresentation n)
    (P : LParam) : Prop :=
  (∀ p : ℕ, p.Prime → ∃ α : Fin n → ℂ,
    univ.val.map α = P.satake p ∧ SatakeAt π.V π.W p α) ∧
  (∀ b ∈ P.arch, b.exponent = 0) ∧
  ∃ (hdim : ∑ r, ArchInduced.blockDim P.arch r = n) (α : ℕ → Fin n → ℂ)
    (M : Submodule ℂ (GL (Fin n) ℝ → ℂ)),
    (∀ p : ℕ, p.Prime → univ.val.map (α p) = P.satake p) ∧
    ArchModStable M ∧ ArchIrred M ∧ (∀ f ∈ M, ArchInduced.IsInducedValue P.arch hdim f) ∧
    π.V = tensorSubmodule M (PadicModel.PiFin α) ∧ π.W = ⊥

structure UnramifiedRepresentation (d : ℕ) extends AdmissibleRepresentation d where
  param : LParam
  valid : param.WellFormed d
  realizes : toAdmissibleRepresentation.RealizesParameters param
  unramified : ∀ p : ℕ, p.Prime → UnramifiedAt V W p

namespace UnramifiedRepresentation
variable {d : ℕ}

def SelfDual (π : UnramifiedRepresentation d) : Prop :=
  GenuineSelfDual π.toAdmissibleRepresentation

def EverywhereTempered (π : UnramifiedRepresentation d) : Prop :=
  GenuineEverywhereTempered π.toAdmissibleRepresentation

def LocallyGeneric (π : UnramifiedRepresentation d) : Prop :=
  GenuineLocallyGeneric π.toAdmissibleRepresentation

def RegularAlgebraic (π : UnramifiedRepresentation d) : Prop :=
  GenuineRegularAlgebraic π.toAdmissibleRepresentation

def DistinctSatake (π : UnramifiedRepresentation d) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : Fin d → ℂ, SatakeAt π.V π.W p a → Function.Injective a

def MatchesAt (π : UnramifiedRepresentation d) {m : ℕ}
    (V W : Submodule ℂ (AdelicGL m → ℂ)) (p : ℕ) : Prop :=
  ∃ (a : Fin d → ℂ) (b : Fin m → ℂ),
    SatakeAt π.V π.W p a ∧ SatakeAt V W p b ∧ univ.val.map a = univ.val.map b

def NearlyEquivalentToAutomorphic (π : UnramifiedRepresentation d) : Prop :=
  ∃ (m : ℕ) (V W : Submodule ℂ (AdelicGL m → ℂ)), IsAutomorphicRep V W ∧
    ∀ᶠ p in atTop, p.Prime → π.MatchesAt V W p

def finiteL (π : UnramifiedRepresentation d) : Coeff := π.param.finiteL

end UnramifiedRepresentation

def TwistsTheorem : Prop :=
  ∀ d : ℕ, 11 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ π : Bool → UnramifiedRepresentation d,
    (∀ i, (π i).SelfDual ∧ (π i).TrivialCentralCharacter ∧ (π i).EverywhereTempered ∧
      (π i).LocallyGeneric ∧ (π i).RegularAlgebraic ∧ (π i).param.arch = archTwists d L ∧
      (π i).DistinctSatake ∧ ¬ (π i).NearlyEquivalentToAutomorphic) ∧
    ∀ χ : PrimChar, twist (π true).finiteL χ ≠ twist (π false).finiteL χ ∧
      (∀ i, PrimitiveFunction (twist (π i).finiteL χ) ∧ IsEntire (twist (π i).finiteL χ) ∧
        ∃ Λ : ℂ → ℂ, TwistCompletion d L χ (π i).finiteL Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
          ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2) ∧
      ∀ i j, SumAsymp (twist (π i).finiteL χ) (twist (π j).finiteL χ) 1 loglog

end Selberg
