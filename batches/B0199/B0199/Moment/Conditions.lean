module

public import B0199.Moment.DetectionDefs
public import B0199.Moment.Columns
public import B0199.Moment.Local.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

open scoped Classical in
def FirstMomentBoundsP : Prop :=
  (∀ (D : Datum) (d : LowDatum D),
    (∀ R j H, (liftSet d R j H).Finite) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ H, ((liftSet d R 2 H).ncard : ℝ) ≤
      (R : ℝ) ^ 2 * (charSample D.p D.L (enlargedSet D) H).ncard) ∧
    (∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ j, 2 ≤ j → Algebra.upperBoundR (fun H =>
        ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ liftableGenerating d H χ}.ncard : ℝ) /
          sc D H - ((liftSet d R j H).ncard : ℝ) / sc D H) (C / R)) ∧
    (∀ R j H, 2 ≤ j → liftSet d R (j + 1) H ⊆ liftSet d R j H) ∧
    ∀ R j H (χ : charSample D.p D.L (enlargedSet D) H),
      ({c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H}.ncard : ℝ) ≤ (R : ℝ) ^ 2) ∧
  ∀ D : Datum,
    (∀ m, 3 ≤ m → (∀ H, Good D m H ⊆ LowGood D H) ∧ ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * sc D H) ∧
    (∃ C : ℝ, ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample D.p D.L (enlargedSet D) H,
      if χ ∈ LowGood D H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ then
        (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) else 0) ≤
        C * sc D H) ∧
    ∀ᶠ H in atTop, ∀ χ, χ ∈ LowGood D H → IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ →
      ∃ d : LowDatum D, liftableGenerating d H χ

def LevelColumnsOfTame : Prop := Local.TameGeneratorsExist → LevelColumnsP

def ZetaSpec : Prop := ∀ D : Datum, IsPrimitiveRoot (zetaL D) D.p

def RootSystemSpec : Prop :=
  ∀ D : Datum, rootSystemP D 1 = zetaL D ∧
    ∀ k, IsPrimitiveRoot (rootSystemP D k) (D.p ^ k) ∧
      rootSystemP D (k + 1) ^ D.p = rootSystemP D k

def MuLogSpec : Prop :=
  ∀ (D : Datum) (a : Additive (rootsOfUnity D.p D.L)),
    zetaL D ^ (muLog D a).val = ((Additive.toMul a : rootsOfUnity D.p D.L) : D.Lˣ)

def UniformiserSpec : Prop := ∀ (D : Datum) (q : PrimeIdeal D.F), ord q (uniformiserAt D q) = 1

def LowLatticesSpec : Prop :=
  ∀ D : Datum, (∀ T ∈ lowLattices D, IsStableLatticeP D.p D.ρ D.Z T) ∧
    ∀ T, IsStableLatticeP D.p D.ρ D.Z T → ∃ T₀ ∈ lowLattices D,
      ∃ e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ (∀ x, e (D.Z x) = D.Z (e x)) ∧ T = e '' T₀

def FormScaleSpec : Prop :=
  ∀ D : Datum, ∀ T ∈ lowLattices D,
    let c := formScale D T
    c ∈ Algebra.adjoin ℚ_[D.p] {D.Z} ∧ Function.Bijective c ∧
    (∀ x ∈ T, ∀ y ∈ T, ‖D.β (c x) y‖ ≤ 1) ∧
    (∃ x y, lam D x ∈ T ∧ y ∈ T ∧ 1 < ‖D.β (c x) y‖) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* Multiplicative (ZMod D.p))
      (u w : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (D.p ^ k), IsLocallyConstant b ∧
        ∀ g h, reductionP D.p k (D.β (c (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomicP D.p D.L g.val) * b h - b (g * h)

def LevelSignSpec : Prop :=
  ∀ D : Datum, ∀ T ∈ lowLattices D, ∀ x y, lam D x ∈ T → lam D y ∈ T →
    ‖D.β (formScale D T y) (lam D x) - (levelSign D T : ℤ) • D.β (formScale D T x) (lam D y)‖ ≤ 1

def LowColumnsSpec : Prop :=
  ∀ D : Datum, ∀ T ∈ lowLattices D, ∀ v, v ∈ lowColumns D T ↔ IsLowColumn D T v

end B0199.Moment.Main
