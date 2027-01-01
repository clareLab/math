module

public import B0199.Moment.DetectionDefs
public import B0199.Moment.Conditions
public import B0199.Moment.Local.Conditions
public import B0199.Moment.Arith.EnlargedConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

open scoped Classical in
def RowCharactersP : Prop :=
  ∀ (D : Datum) (d : LowDatum D),
    let act := extendedAction d
    let dact := extendedDualAction d
    let RM := sectionExtended d
    let RD := sectionExtendedDual d
    let Allowed : PrimeIdeal D.F → Prop := fun q =>
      q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]
    (∀ (q q' q₁ q₁' : PrimeIdeal D.F) (l l₁ : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
        (m m₁ : Residue D d.lattice 1 × ZMod D.p),
      Allowed q → Allowed q' → Allowed q₁ → Allowed q₁' →
      q ≠ q' → q ≠ q₁' → q₁ ≠ q' → q₁ ≠ q₁' →
      dact (selPhi D q) l = l → dact (selPhi D q₁) l₁ = l₁ →
      act (selPhi D q') m = m → act (selPhi D q₁') m₁ = m₁ →
      (∀ v : Place D.F, IsOld (enlargedSet D) v →
        ∃ x : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p,
          ∀ g ∈ decomposition D.L v, RD q l g - RD q₁ l₁ g = dact g x - x) →
      (∀ v : Place D.F, IsOld (enlargedSet D) v → ∃ x : Residue D d.lattice 1 × ZMod D.p,
        ∀ g ∈ decomposition D.L v, RM q' m g - RM q₁' m₁ g = act g x - x) →
      ∀ φ ∈ frobLifts D q, ∀ φ' ∈ frobLifts D q', ∀ φ₁ ∈ frobLifts D q₁,
        ∀ φ₁' ∈ frobLifts D q₁',
        l (RM q' m φ) - RD q l φ' m = l₁ (RM q₁' m₁ φ₁) - RD q₁ l₁ φ₁' m₁) ∧
    (∀ (qi qj : PrimeIdeal D.F) (li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
        (mi mj : Residue D d.lattice 1 × ZMod D.p) (γi γj : ZMod D.p),
      Allowed qi → Allowed qj → qi ≠ qj →
      dact (selPhi D qi) li = li → dact (selPhi D qj) lj = lj →
      act (selPhi D qi) mi = mi → act (selPhi D qj) mj = mj →
      let H := Subgroup.closure (insert (selPhi D qj)
        ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)))
      let ψ : Gal(D.L/D.F) → ZMod D.p := fun h => γi * lj (RM qi mi h) + γj * RD qi li h mj
      IsLocallyConstant ψ ∧ (∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g + ψ h) ∧
      (∀ k, ψ (k * selTau D qi * k⁻¹) =
        γi * lj (act k mi) + γj * (cyclotomicModP D k * li (act k⁻¹ mj))) ∧
      ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ qi → ∀ P : Ideal (𝓞 D.L), P.IsPrime →
        P.LiesOver r.asIdeal → ∀ g ∈ P.inertia Gal(D.L/D.F), ψ g = 0) ∧
    ∃ C : ℝ, ∀ (T : Type) [Field T] [NumberField T] [Algebra D.F T] (q : PrimeIdeal D.F)
      (Z : Finset (PrimeIdeal T)), Allowed q →
      (∀ P ∈ Z, ∃ q₀ ∈ insert q (enlargedSet D), P.asIdeal.LiesOver q₀.asIdeal) →
      (Ideal.absNorm (Arith.rayModulusP D.p Z) : ℝ) ≤ (C * primeNorm q) ^ Module.finrank D.F T

def UnramifiedCupCoboundary : Prop :=
  ∀ (D : Datum) (U : Type) [AddCommGroup U] [Module (ZMod D.p) U] [Finite U]
    [DistribMulAction Gal(D.L/D.F) U],
    (∀ x : U, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F))) →
  ∀ (u : Gal(D.L/D.F) → U) (w : Gal(D.L/D.F) → (U →+ ZMod D.p)),
    IsLocallyConstant u → IsLocallyConstant w →
    (∀ g h, u (g * h) = u g + g • u h) →
    (∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) →
  ∀ q : PrimeIdeal D.F, (D.p : 𝓞 D.F) ∉ q.asIdeal →
    (∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : U, g • x = x) →
    (∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), u g = 0 ∧ w g = 0) →
    ∃ b : decomposition D.L (.inl q) → ZMod D.p, IsLocallyConstant b ∧
      ∀ g h : decomposition D.L (.inl q),
        w g (g • u h) = b g + cyclotomicModP D g * b h - b (g * h)

def RowCharactersConditional : Prop :=
  Local.CupReciprocityOdd → Local.TameCupErrorOdd → Local.TameGeneratorP →
    UnramifiedCupCoboundary →
    (∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) →
    Arith.EnlargedSetSpec → Main.ZetaSpec → Main.LowLatticesSpec → Main.LowColumnsSpec →
    RowCharactersP

end B0199.Moment.Means
