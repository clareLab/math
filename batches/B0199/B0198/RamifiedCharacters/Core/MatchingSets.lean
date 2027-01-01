module

public import B0198.RamifiedCharacters.Core.LabelBound
public import B0198.RamifiedCharacters.Core.SpanningSubsets

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

abbrev LargePosition (D : Datum) (X : ℕ) (a : SquareClass D.F) :=
  {p : oddSupportFinset D a // p.1 ∈ largePrimes D X a}

abbrev extendedMulAction (d : LowDatum D) :
    MulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod 2) where
  smul := extendedAction d
  one_smul := (extendedAction_laws d).1
  mul_smul := (extendedAction_laws d).2.1

def dualLift (d : LowDatum D) (s : Residue D d.lattice 1) (l : Residue D d.lattice 1 →+ ZMod 2) :
    Residue D d.lattice 1 × ZMod 2 →+ ZMod 2 :=
  l.comp (AddMonoidHom.fst _ _) + (AddMonoidHom.mulLeft (l s)).comp (AddMonoidHom.snd _ _)

theorem dualLift_apply (d : LowDatum D) (s : Residue D d.lattice 1)
    (l : Residue D d.lattice 1 →+ ZMod 2) (x : Residue D d.lattice 1 × ZMod 2) :
    dualLift d s l x = l x.1 + l s * x.2 := rfl

theorem dualLift_injective (d : LowDatum D) (s : Residue D d.lattice 1) :
    Function.Injective (dualLift d s) := by
  intro l l' e
  refine AddMonoidHom.ext fun x => ?_
  have h := DFunLike.congr_fun e ((x, 0) : Residue D d.lattice 1 × ZMod 2)
  simpa only [dualLift_apply, mul_zero, add_zero] using h

def IsFar {F : Type} [Field F] [NumberField F] (X : ℕ) (Dstar : ℝ) (p q : PrimeIdeal F) : Prop :=
  Dstar ≤ |cellLogLog X p - cellLogLog X q|

def matchingSet (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) (Dstar : ℝ)
    (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :
    Set (LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) :=
  {l | ∀ i j : LargePosition D X a, IsFar X Dstar i.1.1 j.1.1 → ∀ σ : Gal(D.L/D.F),
    dualLift d (m j.1).1 (l j) (extendedAction d σ (m i.1)) =
      dualLift d (m i.1).1 (l i) (extendedAction d σ⁻¹ (m j.1))}

def fullLabels (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Set (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :=
  {m | m ∈ smallLabels d X a zS ∧
    AddSubgroup.closure {x | ∃ p, p.1 ∈ largePrimes D X a ∧ ∃ g : Gal(D.L/D.F),
      x = extendedAction d g (m p)} = ⊤}

open scoped Classical in
def dualTuples (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) :
    Finset (LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) :=
  Fintype.piFinset fun i : LargePosition D X a => Finset.univ.filter
    fun l : Residue D d.lattice 1 →+ ZMod 2 => ∀ h ∈ frobeniusImage d i.1.1, l h = 0

open scoped Classical in
def offMatching (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) : ℝ :=
  ∑ m ∈ (Set.toFinite (fullLabels d X a zS)).toFinset,
    ∑ l ∈ (dualTuples d X a).filter (fun l => l ∉ matchingSet d X a Dstar m),
      if ∑ i, l i (secondValue d zS i.1 m) = 0 then (1 : ℝ) else -1

theorem labelSet_eq (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    labelSet d X a zS = {m | m ∈ fullLabels d X a zS ∧
      ∀ i : LargePosition D X a, secondValue d zS i.1 m ∈ frobeniusImage d i.1.1} := by
  ext m
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2, fun p _ => frobeniusCondition_iff.1 (h3 p)⟩, h4⟩,
      fun i => frobeniusCondition_iff.1 (h3 i.1)⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, fun p => frobeniusCondition_iff.2 ?_, h4⟩
    by_cases hp : p.1 ∈ largePrimes D X a
    · exact h5 ⟨p, hp⟩
    · exact h3 p hp

open scoped Classical in
theorem card_labelSet_mul_le (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    ((labelSet d X a zS).ncard : ℝ) * ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ) ≤
      ∑ m ∈ (Set.toFinite (fullLabels d X a zS)).toFinset,
        (((dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m).card : ℝ) +
      offMatching d X a Dstar zS := by
  have h := card_conditions_le_matching (Set.toFinite (fullLabels d X a zS)).toFinset
    (fun i : LargePosition D X a => frobeniusImage d i.1.1)
    (fun i m => secondValue d zS i.1 m) (matchingSet d X a Dstar)
  have e : (labelSet d X a zS).ncard = ((Set.toFinite (fullLabels d X a zS)).toFinset.filter
      fun m => ∀ i : LargePosition D X a,
        secondValue d zS i.1 m ∈ frobeniusImage d i.1.1).card := by
    rw [← Set.ncard_coe_finset, labelSet_eq, Finset.coe_filter]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
  rw [e]
  simp only [annihilatorCard_eq_filter]
  unfold offMatching dualTuples
  convert h

end B0198.Moment
