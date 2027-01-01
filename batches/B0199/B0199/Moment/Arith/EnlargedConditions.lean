module

public import B0199.Moment.Arith.Conditions
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

def EnlargedSetSpec : Prop :=
  ∀ D : Datum, IsEnlargedSet D (enlargedSet D)

open scoped Classical in
def PrefixFieldBoundsP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (t : ℕ),
    let K₀ := residualField D d.lattice
    let S' := enlargedSet D
    let Admissible : Set Gal(D.L/D.F) → (Fin t → PrimeIdeal D.F × PrimeIdeal D.F) →
        (Fin t → Gal(D.L/D.F) → ZMod D.p) →
        (Gal(D.L/D.F) → PrefixRingP D d.lattice t) → Prop := fun E P η f =>
      (∀ i, (P i).1 ∉ S' ∧ (P i).2 ∉ S') ∧
      (∀ i, IsLocallyConstant (η i) ∧ ∀ g h, η i (g * h) = η i g + η i h) ∧
      (∀ i (q : PrimeIdeal D.F), q ∉ S' → (∀ j, q ≠ (P j).1 ∧ q ≠ (P j).2) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i g = 0) ∧
      PrefixProblemP d E P η f
    ∃ (J : ℕ) (C : ℝ),
      (∀ E P η f, Admissible E P η f →
        let K := prefixFieldP d η f
        FiniteDimensional D.F K ∧ IsGalois D.F K ∧ K₀ ≤ K ∧
        (∃ a : ℕ, a ≤ t + 2 ^ t * D.n ∧
          Module.finrank D.F K = D.p ^ a * Module.finrank D.F K₀) ∧
        ∀ q : PrimeIdeal D.F, q ∉ S' → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
          (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ K.fixingSubgroup) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (E : ι → Set Gal(D.L/D.F))
        (P : ι → Fin t → PrimeIdeal D.F × PrimeIdeal D.F)
        (η : ι → Fin t → Gal(D.L/D.F) → ZMod D.p)
        (f : ι → Gal(D.L/D.F) → PrefixRingP D d.lattice t) (R : Finset (PrimeIdeal D.F)),
        Fintype.card ι ≤ 2 ^ t → (∀ i, Admissible (E i) (P i) (η i) (f i)) →
        (∀ i j, (P i j).1 ∈ R ∧ (P i j).2 ∈ R) → R.card ≤ 3 * t →
        let T := ⨆ i, prefixFieldP d (η i) (f i)
        let U := {ψ : Gal(D.L/T) →* Multiplicative (ZMod D.p) // IsLocallyConstant ψ ∧
          ∀ q : PrimeIdeal D.F, q ∉ S' → q ∉ R → ∀ Q : Ideal (𝓞 D.L), Q.IsPrime →
            Q.LiesOver q.asIdeal → ∀ g ∈ Q.inertia Gal(D.L/T), ψ g = 1}
        (Finite U ∧ Nat.card U ≤ J) ∧
        Nat.card (ClassGroup (𝓞 T) ⧸
          (powMonoidHom D.p : ClassGroup (𝓞 T) →* ClassGroup (𝓞 T)).range) ≤ J ∧
        ∀ [NumberField T],
          Real.log (absoluteDiscriminant T) ≤ C * (1 + ∑ q ∈ R, Real.log (primeNorm q))

end B0199.Moment.Arith
