module

public import B0199.Moment.Main.LabelBound
public import B0199.Moment.Main.CharacterSums

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

instance residueFintype (d : LowDatum D) : Fintype (Residue D d.lattice 1) :=
  @Fintype.ofFinite _ (residue_finite (lattice_stable d) 1)

instance residueDualFintype (d : LowDatum D) : Fintype (Residue D d.lattice 1 →+ ZMod D.p) :=
  @Fintype.ofFinite _ (residue_module_finite (lattice_stable d))

abbrev LargePosition {F : Type} [Field F] [NumberField F] (H : ℝ) (P : Finset (PrimeIdeal F)) :=
  {q : P // IsLargePrime H q.1}

def dualLift (d : LowDatum D) (s : Residue D d.lattice 1)
    (l : Residue D d.lattice 1 →+ ZMod D.p) : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p :=
  l.comp (AddMonoidHom.fst _ _) - (AddMonoidHom.mulLeft (l s)).comp (AddMonoidHom.snd _ _)

theorem dualLift_apply (d : LowDatum D) (s : Residue D d.lattice 1)
    (l : Residue D d.lattice 1 →+ ZMod D.p) (x : Residue D d.lattice 1 × ZMod D.p) :
    dualLift d s l x = l x.1 - l s * x.2 := rfl

theorem dualLift_injective (d : LowDatum D) (s : Residue D d.lattice 1) :
    Function.Injective (dualLift d s) := by
  intro l l' e
  refine AddMonoidHom.ext fun x => ?_
  have h := DFunLike.congr_fun e ((x, 0) : Residue D d.lattice 1 × ZMod D.p)
  simpa only [dualLift_apply, mul_zero, sub_zero] using h

def IsFarP {F : Type} [Field F] [NumberField F] (H Dstar : ℝ) (q q' : PrimeIdeal F) : Prop :=
  Dstar ≤ |logLevel H q - logLevel H q'|

def matchingValue (d : LowDatum D) {H : ℝ} {P : Finset (PrimeIdeal D.F)}
    (γ : PrimeIdeal D.F → ZMod D.p) (s : P → Residue D d.lattice 1)
    (l : LargePosition H P → (Residue D d.lattice 1 →+ ZMod D.p)) (i j : LargePosition H P)
    (σ : Gal(D.L/D.F)) : ZMod D.p :=
  γ i.1.1 * dualLift d (s j.1) (l j) (extendedAction d σ (s i.1, 1)) +
    γ j.1.1 * cyclotomicModP D σ * dualLift d (s i.1) (l i) (extendedAction d σ⁻¹ (s j.1, 1))

def matchingSet (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ) (s : P → Residue D d.lattice 1) :
    Set (LargePosition H P → (Residue D d.lattice 1 →+ ZMod D.p)) :=
  {l | ∀ i j : LargePosition H P, IsFarP H Dstar i.1.1 j.1.1 → ∀ σ : Gal(D.L/D.F),
    matchingValue d γ s l i j σ = 0}

def fullLabels (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    Set (P → Residue D d.lattice 1) :=
  {s | s ∈ smallLabels d H P γ zS ∧
    AddSubgroup.closure {m | ∃ q : P, IsLargePrime H q.1 ∧
      ∃ g : Gal(D.L/D.F), m = extendedAction d g (s q, 1)} = ⊤}

open scoped Classical in
def dualTuples (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F)) :
    Finset (LargePosition H P → (Residue D d.lattice 1 →+ ZMod D.p)) :=
  Fintype.piFinset fun i => annFinset D.p (frobeniusMap d i.1.1).range

open scoped Classical in
def offMatching (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) : ℝ :=
  ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset,
    ∑ l ∈ (dualTuples d H P).filter (fun l => l ∉ matchingSet d H P γ Dstar s),
      (ZMod.stdAddChar (∑ i, l i (secondValue d γ zS i.1 s)) : ℂ).re

theorem labelSet_eq (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    labelSet d H P γ zS = {s | s ∈ fullLabels d H P γ zS ∧
      ∀ i : LargePosition H P, secondValue d γ zS i.1 s ∈ (frobeniusMap d i.1.1).range} := by
  ext s
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, fun t _ => frobeniusCondition_iff.1 (h2 t)⟩, h3⟩,
      fun i => frobeniusCondition_iff.1 (h2 i.1)⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, fun q => frobeniusCondition_iff.2 ?_, h3⟩
    by_cases hq : IsLargePrime H q.1
    · exact h4 ⟨q, hq⟩
    · exact h2 q hq

set_option linter.deprecated false in
open scoped Classical in
theorem card_labelSet_mul_le (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    ((labelSet d H P γ zS).ncard : ℝ) * ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) ≤
      ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset,
        (((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card : ℝ) +
      offMatching d H P γ Dstar zS := by
  have h := card_conditions_le_matching_p (residue_one_p_smul d.lattice)
    (Set.toFinite (fullLabels d H P γ zS)).toFinset
    (fun i : LargePosition H P => (frobeniusMap d i.1.1).range)
    (fun i s => secondValue d γ zS i.1 s) (matchingSet d H P γ Dstar)
  have e : (labelSet d H P γ zS).ncard = ((Set.toFinite (fullLabels d H P γ zS)).toFinset.filter
      fun s => ∀ i : LargePosition H P,
        secondValue d γ zS i.1 s ∈ (frobeniusMap d i.1.1).range).card := by
    rw [← Set.ncard_coe_finset, labelSet_eq, Finset.coe_filter]
    congr 1
    ext s
    simp only [Set.mem_setOf_eq, Set.Finite.mem_toFinset]
  have hk : ∀ i : LargePosition H P,
      ((annFinset D.p (frobeniusMap d i.1.1).range).card : ℝ) = (kernelCard d i.1.1 : ℝ) :=
    fun i => by rw [card_annFinset_range (residue_one_p_smul d.lattice)]; rfl
  rw [e]
  simp only [← hk]
  unfold offMatching dualTuples
  convert h

end B0199.Moment
