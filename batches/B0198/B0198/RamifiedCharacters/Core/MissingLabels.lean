module

public import B0198.RamifiedCharacters.Core.LabelCounts
public import B0198.RamifiedCharacters.Core.MatchingSets
public import B0198.RamifiedCharacters.Core.ExtendedInertia
public import B0198.RamifiedCharacters.Core.ResidueFormValue
public import B0198.Moment.ReferencePairs

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem isSplitIn_referenceField_of_levelField {d : LowDatum D} {j : ℕ} {p : PrimeIdeal D.F}
    (h : IsSplitIn (levelField d j) p) : IsSplitIn (referenceField d) p := by
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  refine (IntermediateField.mem_fixingSubgroup_iff _ g).1 (h g hg) x ?_
  unfold referenceField at hx
  unfold levelField
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro f hf
  have hsub : {g | g ∈ referenceKernel d ∧
      (∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice (j + 5)) ∧
      g (rootSystem D.L (j + 5) : D.L) = rootSystem D.L (j + 5)} ⊆ referenceKernel d :=
    fun g hg => hg.1
  exact hx f (Subgroup.closure_mono hsub hf)

def MissesLabel (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :
    Prop :=
  ∀ p : oddSupportFinset D a, p.1 ∈ largePrimes D X a → (I (bOf X)).1 ≤ cellLogLog X p.1 →
    cellLogLog X p.1 ≤ (I (bOf X)).2 → IsSplitIn (levelField d (k + 1)) p.1 → (m p).1 ≠ v

theorem window_mem_intervalList (k : ℕ) (i : Fin k) :
    (fun b : ℝ => (b ^ (0.35 : ℝ) + i * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k,
      b ^ (0.35 : ℝ) + (i + 1) * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k)) ∈ intervalList k := by
  unfold intervalList
  exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩)

theorem first_pair_window_mem_intervalList (k : ℕ) :
    (fun b : ℝ => (b ^ (0.72 : ℝ), b ^ (0.76 : ℝ))) ∈ intervalList k := by
  unfold intervalList
  simp

theorem second_pair_window_mem_intervalList (k : ℕ) :
    (fun b : ℝ => (b ^ (0.84 : ℝ), b ^ (0.9 : ℝ))) ∈ intervalList k := by
  unfold intervalList
  simp

theorem exists_missesLabel (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : Local.SectionFamilies) {k X : ℕ} {a : SquareClass D.F} (hbad : ¬ Req D k X a) :
    ∃ d : LowDatum D, HasReferencePair d ∧
      ∃ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
        ∃ m ∈ labelSet d X a zS, ∃ I ∈ intervalList k, ∃ v : Residue D d.lattice 1,
          MissesLabel d k X a I v m := by
  simp only [Req, not_forall] at hbad
  obtain ⟨d, θ, hθ, hcol, hfull, hfail⟩ := hbad
  have hd : HasReferencePair d := ⟨(a, θ), hθ, hcol⟩
  refine ⟨d, hd, unramifiedComponent d a θ,
    (finite_unramifiedCocycles hS d).mem_toFinset.2
      (isUnramifiedCocycle_unramifiedComponent hS hsec hd hθ hcol),
    _, mem_labelSet hS hd hθ hcol hfull, ?_⟩
  have hlab : ∀ p : oddSupportFinset D a,
      (extendedCocycle d a θ (selTau D.L p.1)).1 = inertiaLabel d 2 θ p.1 := fun p => by
    have hp := mem_oddSupportFinset.1 p.2
    rw [extendedCocycle_selTau hS hd hcol hp.1 hp.2]
  by_cases hA : ∀ i : Fin k, ∃ p ∈ largePrimes D X a, IsSplitIn (levelField d (k + 1)) p ∧
      inertiaLabel d 2 θ p = 0 ∧
      bOf X ^ (0.35 : ℝ) + i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k ≤ cellLogLog X p ∧
      cellLogLog X p ≤ bOf X ^ (0.35 : ℝ) + (i + 1) * (bOf X ^ (0.45 : ℝ) -
        bOf X ^ (0.35 : ℝ)) / k
  · have hB := fun h => hfail ⟨hA, h⟩
    obtain ⟨x₀, y₀, h₀⟩ := exists_betaResidue_eq_one (lattice_stable d)
    by_cases hP : ∃ p ∈ largePrimes D X a, IsSplitIn (levelField d (k + 1)) p ∧
        bOf X ^ (0.72 : ℝ) ≤ cellLogLog X p ∧ cellLogLog X p ≤ bOf X ^ (0.76 : ℝ) ∧
        ∃ y, betaResidue D d.lattice (inertiaLabel d 2 θ p) y = 1
    · obtain ⟨p, hp, hps, hp1, hp2, y, hy⟩ := hP
      refine ⟨_, second_pair_window_mem_intervalList k, y, fun q hq h1 h2 hqs e => hB ?_⟩
      have e' : inertiaLabel d 2 θ q.1 = y := (hlab q).symm.trans e
      exact ⟨p, hp, q.1, hq, hps, hqs, hp1, hp2, h1, h2, by rw [e']; exact hy⟩
    · refine ⟨_, first_pair_window_mem_intervalList k, x₀, fun p hp h1 h2 hps e => hP ?_⟩
      have e' : inertiaLabel d 2 θ p.1 = x₀ := (hlab p).symm.trans e
      exact ⟨p.1, hp, hps, h1, h2, y₀, by rw [e']; exact h₀⟩
  · simp only [not_forall] at hA
    obtain ⟨i, hi⟩ := hA
    refine ⟨_, window_mem_intervalList k i, 0, fun p hp h1 h2 hps e => hi ?_⟩
    exact ⟨p.1, hp, hps, (hlab p).symm.trans e, h1, h2⟩

def missingLabels (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) : Set (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :=
  {m | m ∈ fullLabels d X a zS ∧ MissesLabel d k X a I v m}

open scoped Classical in
def offMissing (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) : ℝ :=
  ∑ m ∈ (Set.toFinite (missingLabels d k X a zS I v)).toFinset,
    ∑ l ∈ (dualTuples d X a).filter (fun l => l ∉ matchingSet d X a Dstar m),
      if ∑ i, l i (secondValue d zS i.1 m) = 0 then (1 : ℝ) else -1

open scoped Classical in
theorem card_missing_mul_le (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) :
    (({m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard : ℕ) : ℝ) *
        ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ) ≤
      ∑ m ∈ (Set.toFinite (missingLabels d k X a zS I v)).toFinset,
        (((dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m).card : ℝ) +
      offMissing d k X a Dstar zS I v := by
  have h := card_conditions_le_matching (Set.toFinite (missingLabels d k X a zS I v)).toFinset
    (fun i : LargePosition D X a => frobeniusImage d i.1.1)
    (fun i m => secondValue d zS i.1 m) (matchingSet d X a Dstar)
  have e : {m | m ∈ labelSet d X a zS ∧ MissesLabel d k X a I v m}.ncard =
      ((Set.toFinite (missingLabels d k X a zS I v)).toFinset.filter
        fun m => ∀ i : LargePosition D X a,
          secondValue d zS i.1 m ∈ frobeniusImage d i.1.1).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset, labelSet_eq, missingLabels]
    tauto
  rw [e]
  simp only [annihilatorCard_eq_filter]
  unfold offMissing dualTuples
  convert h

end B0198.Moment
