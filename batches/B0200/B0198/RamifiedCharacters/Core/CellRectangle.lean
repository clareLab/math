module

public import B0198.RamifiedCharacters.Core.CellFacts
public import B0198.RamifiedCharacters.Core.RecordFibres
public import B0198.RamifiedCharacters.Core.OldPlaceSeparation
public import B0198.RamifiedCharacters.Core.ReciprocalSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem ofReal_sign (c : Prop) (ic : Decidable c) :
    ((@ite ℝ c ic 1 (-1) : ℝ) : ℂ) = @ite ℂ c ic 1 (-1) := by
  split_ifs <;> simp

theorem card_le_ncard_primes {F : Type} [Field F] [NumberField F] (R : Finset (PrimeIdeal F))
    (Y : ℝ) (h : ∀ p ∈ R, primeNorm p ≤ Y) :
    (R.card : ℝ) ≤ (({p : PrimeIdeal F | primeNorm p ≤ Y} : Set _).ncard : ℝ) := by
  rw [← Set.ncard_coe_finset]
  exact_mod_cast Set.ncard_le_ncard (fun p hp => h p hp) (finite_primes_le Y)

variable {D : Datum}

open scoped Classical in
def pairRows (d : LowDatum D) (X : ℕ) (U : Finset (PrimeIdeal D.F))
    (s : Residue D d.lattice 1 × ZMod 2) (k : Residue D d.lattice 1 →+ ZMod 2)
    (P : Finset (PrimeIdeal D.F)) (c : ℤ) : Finset (PrimeIdeal D.F) :=
  P.filter fun p => p ∉ U ∧ p ∉ enlargedSet D ∧ Real.exp (bOf X ^ 8) < primeNorm p ∧
    cellIndex X p = c ∧ LabelCondition d p s ∧ ∀ h ∈ frobeniusImage d p, k h = 0

open scoped Classical in
def pairRecord (d : LowDatum D) (U : Finset (PrimeIdeal D.F))
    (s : Residue D d.lattice 1 × ZMod 2) (p : PrimeIdeal D.F) :
    Finset (IntermediateField D.F D.L) × Finset (LowDatum D) ×
      (↥U → (∀ d' : LowDatum D, Residue D d'.lattice 1 → Residue D d'.lattice 1) ×
        (Residue D d.lattice 1 × ZMod 2)) :=
  ((referenceFields' D).toFinset.filter fun K => IsSplitIn K p,
    Finset.univ.filter fun d' => IsSplitIn (referenceField d') p,
    fun y => (fun d' x => sectionV d' p x (selPhi D.L y.1), sectionExtended d p s (selPhi D.L y.1)))

open scoped Classical in
def recordValues (d : LowDatum D) (U : Finset (PrimeIdeal D.F)) :
    Finset (Finset (IntermediateField D.F D.L) × Finset (LowDatum D) ×
      (↥U → (∀ d' : LowDatum D, Residue D d'.lattice 1 → Residue D d'.lattice 1) ×
        (Residue D d.lattice 1 × ZMod 2))) :=
  (referenceFields' D).toFinset.powerset ×ˢ Finset.univ.powerset ×ˢ Finset.univ

open scoped Classical in
theorem pairRecord_mem (d : LowDatum D) (U : Finset (PrimeIdeal D.F))
    (s : Residue D d.lattice 1 × ZMod 2) (p : PrimeIdeal D.F) :
    pairRecord d U s p ∈ recordValues d U :=
  Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
    Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), Finset.mem_univ _⟩⟩

open scoped Classical in
theorem split_iff_of_pairRecord {d : LowDatum D} {U : Finset (PrimeIdeal D.F)}
    {s s' : Residue D d.lattice 1 × ZMod 2} {p p' : PrimeIdeal D.F}
    (h : pairRecord d U s p = pairRecord d U s' p') {K : IntermediateField D.F D.L}
    (hK : K ∈ referenceFields' D) : IsSplitIn K p ↔ IsSplitIn K p' := by
  have e := congrArg (fun r => K ∈ r.1) h
  simp only [pairRecord, Finset.mem_filter, List.mem_toFinset, eq_iff_iff] at e
  exact ⟨fun h' => (e.1 ⟨hK, h'⟩).2, fun h' => (e.2 ⟨hK, h'⟩).2⟩

open scoped Classical in
theorem referenceSplit_iff_of_pairRecord {d : LowDatum D} {U : Finset (PrimeIdeal D.F)}
    {s s' : Residue D d.lattice 1 × ZMod 2} {p p' : PrimeIdeal D.F}
    (h : pairRecord d U s p = pairRecord d U s' p') (d' : LowDatum D) :
    IsSplitIn (referenceField d') p ↔ IsSplitIn (referenceField d') p' := by
  have e := congrArg (fun r => d' ∈ r.2.1) h
  simp only [pairRecord, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at e
  exact e

open scoped Classical in
theorem sectionV_eq_of_pairRecord {d : LowDatum D} {U : Finset (PrimeIdeal D.F)}
    {s s' : Residue D d.lattice 1 × ZMod 2} {p p' : PrimeIdeal D.F}
    (h : pairRecord d U s p = pairRecord d U s' p') (d' : LowDatum D)
    (x : Residue D d'.lattice 1) (y : ↥U) :
    sectionV d' p x (selPhi D.L y.1) = sectionV d' p' x (selPhi D.L y.1) := by
  have e := congrArg (fun r => (r.2.2 y).1 d' x) h
  simpa only [pairRecord] using e

open scoped Classical in
theorem sectionExtended_eq_of_pairRecord {d : LowDatum D} {U : Finset (PrimeIdeal D.F)}
    {s s' : Residue D d.lattice 1 × ZMod 2} {p p' : PrimeIdeal D.F}
    (h : pairRecord d U s p = pairRecord d U s' p') (y : ↥U) :
    sectionExtended d p s (selPhi D.L y.1) = sectionExtended d p' s' (selPhi D.L y.1) := by
  have e := congrArg (fun r => (r.2.2 y).2) h
  simpa only [pairRecord] using e

open scoped Classical in
theorem mem_pairRows {d : LowDatum D} {X : ℕ} {U : Finset (PrimeIdeal D.F)}
    {s : Residue D d.lattice 1 × ZMod 2} {k : Residue D d.lattice 1 →+ ZMod 2}
    {P : Finset (PrimeIdeal D.F)} {c : ℤ} {p : PrimeIdeal D.F} :
    p ∈ pairRows d X U s k P c ↔ p ∈ P ∧ p ∉ U ∧ p ∉ enlargedSet D ∧
      Real.exp (bOf X ^ 8) < primeNorm p ∧ cellIndex X p = c ∧ LabelCondition d p s ∧
        ∀ h ∈ frobeniusImage d p, k h = 0 := by
  unfold pairRows
  rw [Finset.mem_filter]

theorem fixes_of_rows {d : LowDatum D} {p : PrimeIdeal D.F}
    {s : Residue D d.lattice 1 × ZMod 2} {k : Residue D d.lattice 1 →+ ZMod 2}
    (hl : LabelCondition d p s) (hk : ∀ h ∈ frobeniusImage d p, k h = 0) :
    extendedDualAction d (selPhi D.L p) (dualLift d s.1 k) = dualLift d s.1 k ∧
      extendedAction d (selPhi D.L p) s = s := by
  refine ⟨extendedDualAction_dualLift d (fun t => hk _ (mem_frobeniusImage.2 ⟨t, rfl⟩)) hl.2, ?_⟩
  have e : s = (s.1, 1) := Prod.ext rfl hl.1
  rw [e]
  exact extendedAction_label d hl.2

end B0198.Moment
