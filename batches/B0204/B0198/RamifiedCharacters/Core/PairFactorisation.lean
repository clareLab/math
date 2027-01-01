module

public import B0198.RamifiedCharacters.Core.PairWeights

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem ite_mul_div_eq (c : Prop) (ic : Decidable c) (i a b k s x y z : ℝ) :
    i * (@ite ℝ c ic (a * b * k * s) 0 / (x * y * z)) =
      i * (@ite ℝ c ic k 0 / z) * (a / x * (b / y) * s) := by
  split_ifs <;> ring

variable {D : Datum}

open scoped Classical in
theorem pairDeletionTerm_eq_mul (d : LowDatum D) (X : ℕ) (Dstar : ℝ) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U)
    (hpq : p ≠ q) (hpZ : Real.exp (bOf X ^ 8) < primeNorm p)
    (hqZ : Real.exp (bOf X ^ 8) < primeNorm q) (hlp : LabelCondition d p t.2.1)
    (hlq : LabelCondition d q t.2.2) (hdp : ∀ h ∈ frobeniusImage d p, t'.2.1 h = 0)
    (hdq : ∀ h ∈ frobeniusImage d q, t'.2.2 h = 0) :
    pairDeletionTerm d X Dstar U zS t t' p q =
      pairWeight d X Dstar U zS t t' p q *
        (rowFactor d zS U t.1 t'.1 t.2.1 t'.2.1 p * rowFactor d zS U t.1 t'.1 t.2.2 t'.2.2 q *
          (if dualLift d t.2.1.1 t'.2.1 (sectionExtended d q t.2.2 (selPhi D.L p)) +
              dualLift d t.2.2.1 t'.2.2 (sectionExtended d p t.2.1 (selPhi D.L q)) = 0 then
            (1 : ℝ) else -1)) := by
  have h : p ∉ U ∧ q ∉ U ∧ p ≠ q := ⟨hp, hq, hpq⟩
  unfold pairDeletionTerm pairWeight rowFactor
  simp only [dite_eq_left h]
  by_cases hreg : insert p (insert q U) ∈ regularSupports D X
  · simp only [ite_eq_left hreg]
    have hreal := hreg.1
    rw [prod_largePosition_insertPair d X hp hq hpq hreal hpZ hqZ,
      largePrimes_supportTwist hreal X]
    have hfull := (fullLabelsOn_insertPair_iff d zS U hp hq hpq
      (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t).trans
        ⟨fun h' => h'.2.2, fun h' => ⟨hlp, hlq, h'⟩⟩
    have hdual := (zeroExtendedDualTuples_insertPair_iff d U hp hq hpq
      (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t').trans
        ⟨fun h' => h'.2.2, fun h' => ⟨hdp, hdq, h'⟩⟩
    simp only [hfull, hdual, sum_secondValueOn_insertPair d zS U hp hq hpq t t', real_sign_add]
    exact ite_mul_div_eq _ _ _ _ _ _ _ _ _ _
  · simp only [ite_eq_right hreg, zero_mul]

open scoped Classical in
theorem pairWeight_congr (d : LowDatum D) (hS : IsEnlargedSet D (enlargedSet D)) (X : ℕ)
    (Dstar : ℝ) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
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
    pairWeight d X Dstar U zS t t' p q = pairWeight d X Dstar U zS t t' p₀ q₀ := by
  unfold pairWeight
  simp only [dite_eq_left (show p ∉ U ∧ q ∉ U ∧ p ≠ q from ⟨hp, hq, hpq⟩),
    dite_eq_left (show p₀ ∉ U ∧ q₀ ∉ U ∧ p₀ ≠ q₀ from ⟨hp₀, hq₀, hpq₀⟩)]
  have hfwd := mem_regularSupports_insertPair_congr hS X U hp hq hpq hp₀ hq₀ hpq₀ hp₀S hq₀S
    hpZ hqZ hp₀Z hq₀Z hcp hcq hsplit
  have hbwd := mem_regularSupports_insertPair_congr hS X U hp₀ hq₀ hpq₀ hp hq hpq hpS hqS
    hp₀Z hq₀Z hpZ hqZ hcp.symm hcq.symm fun K hK => ⟨(hsplit K hK).1.symm, (hsplit K hK).2.symm⟩
  by_cases hreg : insert p (insert q U) ∈ regularSupports D X
  · have hreg₀ := hfwd hreg
    simp only [ite_eq_left hreg, ite_eq_left hreg₀]
    have hkp : cellLogLog X p = cellLogLog X p₀ := by
      rw [cellLogLog_of_large hpZ, cellLogLog_of_large hp₀Z, hcp]
    have hkq : cellLogLog X q = cellLogLog X q₀ := by
      rw [cellLogLog_of_large hqZ, cellLogLog_of_large hq₀Z, hcq]
    have hfirst := isFirstPair_insertPair_congr d X U hp hq hpq hp₀ hq₀ hpq₀
      (fun x => Real.exp (bOf X ^ 8) < primeNorm x) (iff_of_true hp₀Z hpZ)
      (iff_of_true hq₀Z hqZ) hkp.symm hkq.symm Dstar t t'
    have hsr' := smallRank'_insertPair_congr X U hreg.1 hreg₀.1 hpZ hqZ hp₀Z hq₀Z hsr
    simp only [htp, htq, hfirst, hsr']
  · have hreg₀ : insert p₀ (insert q₀ U) ∉ regularSupports D X := fun h' => hreg (hbwd h')
    simp only [ite_eq_right hreg, ite_eq_right hreg₀]

end B0198.Moment
