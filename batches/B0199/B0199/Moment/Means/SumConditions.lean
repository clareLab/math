module

public import B0199.Moment.Means.Conditions
public import B0199.Moment.Cube.Conditions
public import B0199.Moment.Algebra.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

def PhaseSumsP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (R m : ℕ), 1 ≤ R → 3 ≤ m →
    (-1 : ℤˣ) ^ m = levelSign D d.lattice →
    ∀ (c₀ : (ZMod D.p)ˣ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
      Local.RelationErrorCharacter D c₀ F₀ → ∀ c : ZMod D.p, c ≠ 0 →
      Tendsto (fun H : ℝ => ‖∑ᶠ i ∈ liftSet d R (m - 1) H,
          toComplex (c.val • phaseValueP d i.1.1 m F₀ i.2.1)‖ / sc D H) atTop (𝓝 0)

end B0199.Moment.Means
