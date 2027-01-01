module

public import B0198.Moment.Supports
public import B0198.Moment.ReferencePairs
public import B0198.Moment.Local.Conditions

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField Filter Topology

open scoped Classical in
def RowCharacters : Prop :=
  ∀ (D : Datum) (d : LowDatum D),
    let act := extendedAction d
    let dact := extendedDualAction d
    let RM := sectionExtended d
    let RD := sectionExtendedDual d
    let Admissible : PrimeIdeal D.F → Prop := fun p =>
      (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D
    (∀ (p q p' q' : PrimeIdeal D.F) (l l' : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
        (m m' : Residue D d.lattice 1 × ZMod 2),
      Admissible p → Admissible q → Admissible p' → Admissible q' →
      p ≠ q → p ≠ q' → p' ≠ q → p' ≠ q' →
      dact (selPhi D.L p) l = l → dact (selPhi D.L p') l' = l' →
      act (selPhi D.L q) m = m → act (selPhi D.L q') m' = m' →
      (∀ v : Place D.F, IsOld (enlargedSet D) v →
        ∃ x : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2,
          ∀ g ∈ decomposition D.L v, RD p l g - RD p' l' g = dact g x - x) →
      (∀ v : Place D.F, IsOld (enlargedSet D) v → ∃ x : Residue D d.lattice 1 × ZMod 2,
        ∀ g ∈ decomposition D.L v, RM q m g - RM q' m' g = act g x - x) →
      l (RM q m (selPhi D.L p)) + RD p l (selPhi D.L q) m =
        l' (RM q' m' (selPhi D.L p')) + RD p' l' (selPhi D.L q') m') ∧
    (∀ (p q : PrimeIdeal D.F) (lp lq : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
        (mp mq : Residue D d.lattice 1 × ZMod 2),
      Admissible p → Admissible q → p ≠ q →
      dact (selPhi D.L p) lp = lp → dact (selPhi D.L q) lq = lq →
      act (selPhi D.L p) mp = mp → act (selPhi D.L q) mq = mq →
      let H := Subgroup.closure (insert (selPhi D.L q)
        ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)))
      let ψ : Gal(D.L/D.F) → ZMod 2 := fun h => lq (RM p mp h) + RD p lp h mq
      IsLocallyConstant ψ ∧ (∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g + ψ h) ∧
      (∀ k, ψ (k * selTau D.L p * k⁻¹) = lq (act k mp) + lp (act k⁻¹ mq)) ∧
      ∀ r : PrimeIdeal D.F, Admissible r → r ≠ p → ∀ P : Ideal (𝓞 D.L), P.IsPrime →
        P.LiesOver r.asIdeal → ∀ g ∈ P.inertia Gal(D.L/D.F), ψ g = 0) ∧
    ∃ C : ℝ, ∀ (T : Type) [Field T] [NumberField T] [Algebra D.F T] (p : PrimeIdeal D.F)
      (Z : Finset (PrimeIdeal T)), Admissible p →
      (∀ P ∈ Z, ∃ p₀ ∈ insert p (enlargedSet D), P.asIdeal.LiesOver p₀.asIdeal) →
      (Ideal.absNorm (rayModulus Z) : ℝ) ≤ (C * primeNorm p) ^ Module.finrank D.F T

def PhaseSumsPaired : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (R j : ℕ), 1 ≤ R → 8 ≤ j →
    ∀ F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle,
      B0198.Moment.Local.HalfCountCharacter D.F D.L F₀ →
      B0198.Cohomology.Statements.RelativePhase →
      Tendsto (fun X : ℕ =>
        (∑ᶠ i ∈ liftSet' d R j X, toComplex (phaseValue d i.1.1 j F₀ i.2.1)).re /
          Nat.card (sample (Set.univ : Set (SquareClass D.F)) X)) atTop (𝓝 0)

end B0198.Moment.Means
