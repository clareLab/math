module

public import B0198.RamifiedCharacters.Core.FirstPairsOn
public import B0198.RamifiedCharacters.Core.MissingLabels

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

def MissesLabelOn (d : LowDatum D) (k X : ℕ) {P : Finset (PrimeIdeal D.F)}
    (Q : Set (PrimeIdeal D.F)) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1)
    (m : P → Residue D d.lattice 1 × ZMod 2) : Prop :=
  ∀ p : P, p.1 ∈ Q → (I (bOf X)).1 ≤ cellLogLog X p.1 → cellLogLog X p.1 ≤ (I (bOf X)).2 →
    IsSplitIn (levelField d (k + 1)) p.1 → (m p).1 ≠ v

def missingLabelsOn (d : LowDatum D) (k X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) : Set (P → Residue D d.lattice 1 × ZMod 2) :=
  {m | m ∈ fullLabelsOn d P Q zS ∧ MissesLabelOn d k X Q I v m}

open scoped Classical in
def offMissingOn (d : LowDatum D) (k X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) : ℝ :=
  ∑ m ∈ (Set.toFinite (missingLabelsOn d k X P Q zS I v)).toFinset,
    ∑ l ∈ (dualTuplesOn d P Q).filter (fun l => l ∉ matchingSetOn d X P Q Dstar m),
      if ∑ i, l i (secondValueOn d zS i.1 m) = 0 then (1 : ℝ) else -1

theorem offMissing_eq_offMissingOn (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F)
    (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) :
    offMissing d k X a Dstar zS I v =
      offMissingOn d k X (oddSupportFinset D a) (largePrimes D X a) Dstar zS I v :=
  rfl

open scoped Classical in
def missingFirstPairTerm (d : LowDatum D) (k X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) (p q : PrimeIdeal D.F) : ℝ :=
  ∑ m ∈ (Set.toFinite (missingLabelsOn d k X P Q zS I v)).toFinset,
    ∑ l ∈ (zeroExtendedDualTuples d P Q).filter
        (fun l => IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q),
      if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1

open scoped Classical in
theorem sum_offending_eq_sum_firstPairs (d : LowDatum D) (X : ℕ)
    (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F)) {Dstar : ℝ} (hD : 0 < Dstar)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (hkey : Set.InjOn (cellLogLog X) {p | p ∈ P ∧ p ∈ Q}) (m : P → Residue D d.lattice 1 × ZMod 2) :
    ∑ l ∈ (dualTuplesOn d P Q).filter (fun l => l ∉ matchingSetOn d X P Q Dstar m),
        (if ∑ i, l i (secondValueOn d zS i.1 m) = 0 then (1 : ℝ) else -1) =
      ∑ p ∈ P, ∑ q ∈ P.erase p, ∑ l ∈ (zeroExtendedDualTuples d P Q).filter
          (fun l => IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q),
        (if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1) := by
  have e : ∑ l ∈ (dualTuplesOn d P Q).filter (fun l => l ∉ matchingSetOn d X P Q Dstar m),
      (if ∑ i, l i (secondValueOn d zS i.1 m) = 0 then (1 : ℝ) else -1) =
      ∑ l ∈ (zeroExtendedDualTuples d P Q).filter
          (fun l => ∃ p q, OffendingOn d X P Q Dstar m l p q),
        (if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1) := by
    refine Finset.sum_nbij' zeroExtend (fun l i => l i.1) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases h : x.1 ∈ Q
        · rw [ite_eq_left h, zeroExtend_of_mem l x h]
          exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 ⟨x, h⟩)).2
        · rw [ite_eq_right h, zeroExtend_of_not_mem l x h]
      · simp only [matchingSetOn, Set.mem_ofPred_eq] at hl2
        by_contra hc
        refine hl2 fun i j hij σ => ?_
        by_contra hne
        refine hc ⟨i.1.1, j.1.1, i.1.2, j.1.2, i.2, j.2, hij, σ, ?_⟩
        show dualLift d (m j.1).1 (zeroExtend l j.1) (extendedAction d σ (m i.1)) +
          dualLift d (m i.1).1 (zeroExtend l i.1) (extendedAction d σ⁻¹ (m j.1)) ≠ 0
        rw [zeroExtend_of_mem l j.1 j.2, zeroExtend_of_mem l i.1 i.2]
        exact (zmod_two_ne_iff _ _).1 hne
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 i.1)).2
        rwa [ite_eq_left i.2] at h
      · obtain ⟨p, q, hp, hq, hpQ, hqQ, hf, σ, hσ⟩ := hl2
        simp only [matchingSetOn, Set.mem_ofPred_eq]
        intro h
        exact (zmod_two_ne_iff _ _).2 hσ (h ⟨⟨p, hp⟩, hpQ⟩ ⟨⟨q, hq⟩, hqQ⟩ hf σ)
    · intro l _
      exact zeroExtend_restrict l
    · intro l hl
      obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
      funext x
      by_cases h : x.1 ∈ Q
      · rw [zeroExtend_of_mem _ x h]
      · rw [zeroExtend_of_not_mem _ x h]
        have h' := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 x)).2
        rw [ite_eq_right h] at h'
        exact h'.symm
    · intro l _
      rw [sum_zeroExtend]
  rw [e]
  exact sum_eq_sum_firstPairs_on P hkey (fun l => OffendingOn d X P Q Dstar m l)
    (fun l p q h => ⟨h.1, h.2.1⟩) (fun l p q h => ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2.1⟩⟩)
    (fun l p q h => offendingOn_symm h) (fun l p => not_offendingOn_self hD m l p) _ _

open scoped Classical in
theorem offMissingOn_eq_sum_firstPairTerm (d : LowDatum D) (k X : ℕ)
    (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F)) {Dstar : ℝ} (hD : 0 < Dstar)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (hkey : Set.InjOn (cellLogLog X) {p | p ∈ P ∧ p ∈ Q}) :
    offMissingOn d k X P Q Dstar zS I v =
      ∑ p ∈ P, ∑ q ∈ P.erase p, missingFirstPairTerm d k X P Q Dstar zS I v p q := by
  unfold offMissingOn missingFirstPairTerm
  conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => sum_offending_eq_sum_firstPairs d X P Q hD zS hkey m

end B0198.Moment
