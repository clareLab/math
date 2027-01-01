module

public import B0199.Moment.Defs
public import Mathlib.GroupTheory.PGroup

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic B0199.Moment NumberField

def TameGeneratorsExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (ζ : Lˣ), IsPrimitiveRoot ζ p →
  ∀ q : PrimeIdeal K, (p : 𝓞 K) ∉ q.asIdeal →
    ∃ τ φ : Gal(L/K), IsNormalisedTame p K L ζ q τ ∧ φ ∈ decomposition L (.inl q) ∧
      IsFrobenius L q (primeAbove L q) φ

def TameGeneratorP : Prop :=
  ∀ (D : Datum) (q : PrimeIdeal D.F), (D.p : 𝓞 D.F) ∉ q.asIdeal →
    IsNormalisedTame D.p D.F D.L (zetaL D) q (selTau D q) ∧
    selPhi D q ∈ decomposition D.L (.inl q) ∧
    IsFrobenius D.L q (primeAbove D.L q) (selPhi D q) ∧
    ∀ (M : Type) [AddCommGroup M] [Finite M] [DistribMulAction Gal(D.L/D.F) M],
      IsAddPGroup D.p M →
      (∀ x : M, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F))) →
      (∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∃ k : ℕ, ∀ x : M,
        g ^ (D.p ^ k) • x = x) →
      ∀ z : Gal(D.L/D.F) → M, IsLocallyConstant z → (∀ g h, z (g * h) = z g + g • z h) →
        z (selTau D q) = 0 →
        (∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z g = 0) ∧
        ((∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : M, g • x = x) →
          ∀ k g, g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) → z (k * g * k⁻¹) = 0)

def TameReciprocityAll : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → CoreInputs p →
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (ζ : Lˣ), IsPrimitiveRoot ζ p →
  ∀ ω : (muModule p K L).Two, (muModule p K L).Continuous₂ ω → (muModule p K L).d₂ ω = 0 →
  ∀ (Zs : Finset (PrimeIdeal K)) (τ φ : PrimeIdeal K → Gal(L/K)),
    (∀ q ∈ Zs, (p : 𝓞 K) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] ∧
      IsNormalisedTame p K L ζ q (τ q) ∧ φ q ∈ decomposition L (.inl q) ∧
      IsFrobenius L q (primeAbove L q) (φ q) ∧
      IsTameInflated p K L q (fun g h : decomposition L (.inl q) => ω g.1 h.1)) →
    (∀ v : B0198.Arithmetic.Place K, (∀ q ∈ Zs, v ≠ .inl q) →
      ∃ b : ((muModule p K L).restrict (decomposition L v)).One, IsLocallyConstant b ∧
        ((muModule p K L).restrict (decomposition L v)).d₁ b = fun g h => ω g.1 h.1) →
    ∑ q ∈ Zs, relationError (φ q) (τ q) (Ideal.absNorm q.asIdeal) ω = 0

def CupReciprocityOdd : Prop :=
  ∀ (D : Datum) (U : Type) [AddCommGroup U] [Module (ZMod D.p) U] [Finite U]
    [DistribMulAction Gal(D.L/D.F) U],
    (∀ x : U, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F))) →
  ∀ (u : Gal(D.L/D.F) → U) (w : Gal(D.L/D.F) → (U →+ ZMod D.p)),
    IsLocallyConstant u → IsLocallyConstant w →
    (∀ g h, u (g * h) = u g + g • u h) →
    (∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) →
  ∀ Zs : Finset (PrimeIdeal D.F),
    (∀ q ∈ Zs, (D.p : 𝓞 D.F) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] ∧
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : U, g • x = x) →
    let e : Gal(D.L/D.F) → Gal(D.L/D.F) → ZMod D.p := fun g h => w g (g • u h)
    (∀ v : B0198.Arithmetic.Place D.F, (∀ q ∈ Zs, v ≠ .inl q) →
      ∃ b : decomposition D.L v → ZMod D.p, IsLocallyConstant b ∧ ∀ g h : decomposition D.L v,
        e g h = b g + cyclotomicModP D g * b h - b (g * h)) →
    ∀ φ : PrimeIdeal D.F → Gal(D.L/D.F), (∀ q ∈ Zs, φ q ∈ frobLifts D q) →
      ∑ q ∈ Zs, relationError (φ q) (selTau D q) (Ideal.absNorm q.asIdeal) e = 0

def TameCupErrorOdd : Prop :=
  ∀ (D : Datum) (U : Type) [AddCommGroup U] [Module (ZMod D.p) U] [Finite U]
    [DistribMulAction Gal(D.L/D.F) U],
    (∀ x : U, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F))) →
  ∀ (u : Gal(D.L/D.F) → U) (w : Gal(D.L/D.F) → (U →+ ZMod D.p)),
    IsLocallyConstant u → IsLocallyConstant w →
    (∀ g h, u (g * h) = u g + g • u h) →
    (∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) →
  ∀ q : PrimeIdeal D.F, (D.p : 𝓞 D.F) ∉ q.asIdeal → Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] →
    (∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : U, g • x = x) →
    ∀ φ ∈ frobLifts D q,
      relationError φ (selTau D q) (Ideal.absNorm q.asIdeal) (fun g h => w g (g • u h)) =
        w φ (u (selTau D q)) - w (selTau D q) (u φ)

def RelationErrorCharacter (D : Datum) (c : (ZMod D.p)ˣ)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) : Prop :=
  ∀ (z : relativeCycles (localL D.F D.L)) (Zs : Finset (PrimeIdeal D.F))
    (e : PrimeIdeal D.F → ZMod D.p), z.val.1 = 0 →
    (∀ q ∈ Zs, q ∉ D.S ∧ (D.p : 𝓞 D.F) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) →
    (∀ v : B0198.Arithmetic.Place D.F, (∀ q ∈ Zs, v ≠ .inl q) → IsBoundary (z.val.2 v)) →
    (∀ q ∈ Zs, (∀ g h, ((Additive.toMul (z.val.2 (.inl q) g h) : D.Lˣ) : D.L) ^ D.p = 1) ∧
      IsTameInflated D.p D.F D.L q (z.val.2 (.inl q))) →
    (∀ q ∈ Zs, ∀ (hφ : selPhi D q ∈ decomposition D.L (.inl q))
      (hτ : selTau D q ∈ decomposition D.L (.inl q)),
      (zetaL D : D.L) ^ (e q).val =
        ((Additive.toMul (relationError (⟨selPhi D q, hφ⟩ : decomposition D.L (.inl q))
          ⟨selTau D q, hτ⟩ (Ideal.absNorm q.asIdeal) (z.val.2 (.inl q))) : D.Lˣ) : D.L)) →
    F₀ (QuotientAddGroup.mk z) =
      (((∑ q ∈ Zs, (((c : ZMod D.p) * e q).val : ℚ) / D.p : ℚ)) : Circle)

def LamRelativePhase : Prop :=
  ∀ (V : Type) (X : DiscreteModule) (Y : V → DiscreteModule)
    (r : ∀ v, Localization X (Y v)) (P : LamPairing X) (C : LamLocalConditions r P)
    (F : RelativeGroup r →+ Circle) (m : ℕ), 2 ≤ m → IsExactLamLevel P m →
    (∃ μ : P.D →+ P.D, (∀ x y, P.form (P.lam x) y = P.form x (μ y)) ∧
      (∀ x y, P.form x (P.lam y) = P.form (μ x) y) ∧ ∀ x, P.lam^[2] x = 0 → μ^[2] x = 0) →
    ∀ (c : X.G → P.D) (a : LamLift C m c),
      ∃ z : relativeCycles r, z.val = a.pair ∧
        (∀ b : LamLift C m c, ∃ w : relativeCycles r,
          w.val = b.pair ∧ z - w ∈ relativeBoundaries r) ∧
        F (QuotientAddGroup.mk z) = lamPhase F C m c ∧
        (∀ N : ℕ, (∀ x : P.D, P.lam^[2] x = 0 → N • x = 0) → N • lamPhase F C m c = 0) ∧
        ((∃ b : LamLift C m c, P.differential b.u = 0 ∧ ∀ v g, b.u ((r v).res g) = b.y v g) →
          lamPhase F C m c = 0)

end B0199.Moment.Local
