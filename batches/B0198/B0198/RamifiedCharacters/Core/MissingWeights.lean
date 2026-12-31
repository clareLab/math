module

public import B0198.RamifiedCharacters.Core.MissingFactorisation

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

open scoped Classical in
theorem abs_missingPairWeight_le (d : LowDatum D) (k X : ℕ) (Dstar : ℝ) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) :
    |missingPairWeight d k X Dstar I v U zS t t' p q| ≤ 1 := by
  unfold missingPairWeight
  have hP : (1 : ℝ) ≤ ∏ x ∈ U.filter (fun x => Real.exp (bOf X ^ 8) < primeNorm x),
      (annihilatorCard d x : ℝ) :=
    Finset.one_le_prod₀ fun x _ => by exact_mod_cast annihilatorCard_pos d x
  have hP0 := zero_lt_one.trans_le hP
  by_cases h : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · simp only [dite_eq_left h]
    by_cases hreg : insert p (insert q U) ∈ levelRegularSupports D k X
    · simp only [ite_eq_left hreg]
      rw [abs_mul, abs_div, abs_of_pos hP0]
      have hi : |B0198.Sums.indicator (SmallRank' D X
          (supportTwist D (insert p (insert q U))))| ≤ 1 := by
        rw [abs_of_nonneg (indicator_nonneg _)]
        exact indicator_le_one _
      exact (mul_le_mul hi ((div_le_one hP0).2 ((abs_ite_sign_le _ _ _ _).trans hP))
        (div_nonneg (abs_nonneg _) hP0.le) zero_le_one).trans (one_mul 1).le
    · simp only [ite_eq_right hreg, abs_zero]
      exact zero_le_one
  · simp only [dite_eq_right h, abs_zero]
    exact zero_le_one

open scoped Classical in
theorem missingPairWeight_congr (d : LowDatum D) (hS : IsEnlargedSet D (enlargedSet D))
    (k X : ℕ) (Dstar : ℝ) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1)
    (U : Finset (PrimeIdeal D.F)) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) {p q p₀ q₀ : PrimeIdeal D.F} (hp : p ∉ U)
    (hq : q ∉ U) (hpq : p ≠ q) (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀)
    (hpS : p ∉ enlargedSet D) (hqS : q ∉ enlargedSet D) (hp₀S : p₀ ∉ enlargedSet D)
    (hq₀S : q₀ ∉ enlargedSet D) (hpZ : Real.exp (bOf X ^ 8) < primeNorm p)
    (hqZ : Real.exp (bOf X ^ 8) < primeNorm q) (hp₀Z : Real.exp (bOf X ^ 8) < primeNorm p₀)
    (hq₀Z : Real.exp (bOf X ^ 8) < primeNorm q₀) (hcp : cellIndex X p₀ = cellIndex X p)
    (hcq : cellIndex X q₀ = cellIndex X q)
    (hsplit : ∀ K ∈ referenceFields' D, (IsSplitIn K p₀ ↔ IsSplitIn K p) ∧
      (IsSplitIn K q₀ ↔ IsSplitIn K q))
    (hlevel : ∀ K ∈ levelFields' D (k + 1), (IsSplitIn K p₀ ↔ IsSplitIn K p) ∧
      (IsSplitIn K q₀ ↔ IsSplitIn K q))
    (hsr : ∀ d' : LowDatum D, HasReferencePair d' →
      (IsSplitIn (referenceField d') p ↔ IsSplitIn (referenceField d') p₀) ∧
      (IsSplitIn (referenceField d') q ↔ IsSplitIn (referenceField d') q₀) ∧
      ∀ (s : Residue D d'.lattice 1), ∀ x ∈ U,
        sectionV d' p s (selPhi D.L x) = sectionV d' p₀ s (selPhi D.L x) ∧
        sectionV d' q s (selPhi D.L x) = sectionV d' q₀ s (selPhi D.L x))
    (htp : ∀ y : ↥U, sectionExtended d p t.2.1 (selPhi D.L y.1) =
      sectionExtended d p₀ t.2.1 (selPhi D.L y.1))
    (htq : ∀ y : ↥U, sectionExtended d q t.2.2 (selPhi D.L y.1) =
      sectionExtended d q₀ t.2.2 (selPhi D.L y.1)) :
    missingPairWeight d k X Dstar I v U zS t t' p q =
      missingPairWeight d k X Dstar I v U zS t t' p₀ q₀ := by
  unfold missingPairWeight
  simp only [dite_eq_left (show p ∉ U ∧ q ∉ U ∧ p ≠ q from ⟨hp, hq, hpq⟩),
    dite_eq_left (show p₀ ∉ U ∧ q₀ ∉ U ∧ p₀ ≠ q₀ from ⟨hp₀, hq₀, hpq₀⟩)]
  have hfwd := mem_levelRegularSupports_insertPair_congr hS k X U hp hq hpq hp₀ hq₀ hpq₀ hp₀S
    hq₀S hpZ hqZ hp₀Z hq₀Z hcp hcq hsplit hlevel
  have hbwd := mem_levelRegularSupports_insertPair_congr hS k X U hp₀ hq₀ hpq₀ hp hq hpq hpS
    hqS hp₀Z hq₀Z hpZ hqZ hcp.symm hcq.symm
    (fun K hK => ⟨(hsplit K hK).1.symm, (hsplit K hK).2.symm⟩)
    (fun K hK => ⟨(hlevel K hK).1.symm, (hlevel K hK).2.symm⟩)
  by_cases hreg : insert p (insert q U) ∈ levelRegularSupports D k X
  · have hreg₀ := hfwd hreg
    simp only [ite_eq_left hreg, ite_eq_left hreg₀]
    have hkp : cellLogLog X p = cellLogLog X p₀ := by
      rw [cellLogLog_of_large hpZ, cellLogLog_of_large hp₀Z, hcp]
    have hkq : cellLogLog X q = cellLogLog X q₀ := by
      rw [cellLogLog_of_large hqZ, cellLogLog_of_large hq₀Z, hcq]
    have hfirst := isFirstPair_insertPair_congr d X U hp hq hpq hp₀ hq₀ hpq₀
      (fun x => Real.exp (bOf X ^ 8) < primeNorm x) (iff_of_true hp₀Z hpZ)
      (iff_of_true hq₀Z hqZ) hkp.symm hkq.symm Dstar t t'
    have hsr' := smallRank'_insertPair_congr X U hreg.1.1 hreg₀.1.1 hpZ hqZ hp₀Z hq₀Z hsr
    simp only [htp, htq, hfirst, hsr']
  · have hreg₀ : insert p₀ (insert q₀ U) ∉ levelRegularSupports D k X := fun h' => hreg (hbwd h')
    simp only [ite_eq_right hreg, ite_eq_right hreg₀]

end B0198.Moment
