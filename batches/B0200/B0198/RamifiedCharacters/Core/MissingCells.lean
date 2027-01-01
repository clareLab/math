module

public import B0198.RamifiedCharacters.Core.MissingWeights
public import B0198.RamifiedCharacters.Core.CellSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

open scoped Classical in
theorem missingPairDeletionTerm_ne_zero {d : LowDatum D} {k X : ℕ} {Dstar : ℝ} {I : ℝ → ℝ × ℝ}
    {v : Residue D d.lattice 1} {U : Finset (PrimeIdeal D.F)}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    {t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)}
    {t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)} {p q : PrimeIdeal D.F}
    (h : missingPairDeletionTerm d k X Dstar I v U zS t t' p q ≠ 0) :
    ∃ h : p ∉ U ∧ q ∉ U ∧ p ≠ q, insert p (insert q U) ∈ levelRegularSupports D k X ∧
      IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
        (largePrimes D X (supportTwist D (insert p (insert q U)))) Dstar
        ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t)
        ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t')) p q := by
  unfold missingPairDeletionTerm at h
  by_cases h1 : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · simp only [dite_eq_left h1] at h
    by_cases h2 : insert p (insert q U) ∈ levelRegularSupports D k X
    · refine ⟨h1, h2, ?_⟩
      simp only [ite_eq_left h2] at h
      by_contra hc
      apply h
      rw [ite_eq_right fun hc' => hc hc'.2.2, zero_div, mul_zero]
    · simp only [ite_eq_right h2] at h
      exact absurd rfl h
  · simp only [dite_eq_right h1] at h
    exact absurd rfl h

open scoped Classical in
theorem missingPairDeletionTerm_ne_zero_rows {d : LowDatum D} {k X : ℕ} {Dstar : ℝ}
    {I : ℝ → ℝ × ℝ} {v : Residue D d.lattice 1}
    {U : Finset (PrimeIdeal D.F)} {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    {t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)}
    {t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)} {P : Finset (PrimeIdeal D.F)} {p q : PrimeIdeal D.F}
    (hpP : p ∈ P) (hqP : q ∈ P) (h : missingPairDeletionTerm d k X Dstar I v U zS t t' p q ≠ 0) :
    p ∈ pairRows d X U t.2.1 t'.2.1 P (cellIndex X p) ∧
      q ∈ pairRows d X U t.2.2 t'.2.2 P (cellIndex X q) := by
  unfold missingPairDeletionTerm at h
  by_cases h1 : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · simp only [dite_eq_left h1] at h
    by_cases h2 : insert p (insert q U) ∈ levelRegularSupports D k X
    · simp only [ite_eq_left h2] at h
      have hreal := h2.1.1
      by_cases hc : (insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t ∈ missingLabelsOn d k X
            (insert p (insert q U)) (largePrimes D X (supportTwist D (insert p (insert q U))))
              zS I v ∧
          (insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t' ∈ zeroExtendedDualTuples d
            (insert p (insert q U)) (largePrimes D X (supportTwist D (insert p (insert q U)))) ∧
          IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
            (largePrimes D X (supportTwist D (insert p (insert q U)))) Dstar
            ((insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t)
            ((insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t')) p q
      · obtain ⟨hpQ, hqQ, -⟩ := offendingOn_insertPair h1.1 h1.2.1 h1.2.2 hc.2.2.2.1
        rw [largePrimes_supportTwist hreal X] at hpQ hqQ hc
        have hpZ := hpQ.2
        have hqZ := hqQ.2
        obtain ⟨hlp, hlq, -⟩ := (fullLabelsOn_insertPair_iff d zS U h1.1 h1.2.1 h1.2.2
          (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t).1 hc.1.1
        obtain ⟨hdp, hdq, -⟩ := (zeroExtendedDualTuples_insertPair_iff d U h1.1 h1.2.1 h1.2.2
          (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t').1 hc.2.1
        obtain ⟨a, ha⟩ := hreal
        have hpS : p ∉ enlargedSet D := ((Set.ext_iff.1 ha p).2 (Finset.mem_insert_self p _)).1
        have hqS : q ∉ enlargedSet D := ((Set.ext_iff.1 ha q).2
          (Finset.mem_insert_of_mem (Finset.mem_insert_self q U))).1
        exact ⟨mem_pairRows.2 ⟨hpP, h1.1, hpS, hpZ, rfl, hlp, hdp⟩,
          mem_pairRows.2 ⟨hqP, h1.2.1, hqS, hqZ, rfl, hlq, hdq⟩⟩
      · exfalso
        apply h
        rw [ite_eq_right hc, zero_div, mul_zero]
    · simp only [ite_eq_right h2] at h
      exact absurd rfl h
  · simp only [dite_eq_right h1] at h
    exact absurd rfl h

open scoped Classical in
theorem abs_sum_missingPairDeletion_le_cells (d : LowDatum D) {k X : ℕ} (hb : 0 < bOf X) (Dstar : ℝ)
    (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1)
    (U : Finset (PrimeIdeal D.F)) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (P : Finset (PrimeIdeal D.F))
    (hP : ∀ p ∈ P, primeNorm p ≤ X) :
    |∑ p ∈ P, ∑ q ∈ P, missingPairDeletionTerm d k X Dstar I v U zS t t' p q| ≤
      ∑ cp ∈ cellSet X, ∑ cq ∈ cellSet X,
        |∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          missingPairDeletionTerm d k X Dstar I v U zS t t' p q| := by
  have hrows : ∀ (s : Residue D d.lattice 1 × ZMod 2) (κ : Residue D d.lattice 1 →+ ZMod 2) c p,
      p ∈ pairRows d X U s κ P c ↔
        p ∈ P ∧ p ∈ pairRows d X U s κ P (cellIndex X p) ∧ cellIndex X p = c := by
    intro s κ c p
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem_pairRows.1 h
      exact ⟨h1, mem_pairRows.2 ⟨h1, h2, h3, h4, rfl, h6, h7⟩, h5⟩
    · rintro ⟨-, h, rfl⟩
      exact h
  have hC : ∀ (s : Residue D d.lattice 1 × ZMod 2) (κ : Residue D d.lattice 1 →+ ZMod 2),
      ∀ p ∈ P, p ∈ pairRows d X U s κ P (cellIndex X p) → cellIndex X p ∈ cellSet X :=
    fun s κ p hp h => cellIndex_mem_cellSet hb (mem_pairRows.1 h).2.2.2.1 (hP p hp)
  have e : ∑ p ∈ P, ∑ q ∈ P, missingPairDeletionTerm d k X Dstar I v U zS t t' p q =
      ∑ cp ∈ cellSet X, ∑ cq ∈ cellSet X,
        ∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          missingPairDeletionTerm d k X Dstar I v U zS t t' p q := by
    have inner : ∀ p ∈ P, ∑ q ∈ P, missingPairDeletionTerm d k X Dstar I v U zS t t' p q =
        ∑ cq ∈ cellSet X, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          missingPairDeletionTerm d k X Dstar I v U zS t t' p q := fun p hp =>
      sum_eq_sum_cells P (cellIndex X) (cellSet X) (fun c => pairRows d X U t.2.2 t'.2.2 P c)
        (hrows _ _) (hC _ _) _ fun q hq hne => (missingPairDeletionTerm_ne_zero_rows hp hq hne).2
    rw [Finset.sum_congr rfl inner]
    rw [sum_eq_sum_cells P (cellIndex X) (cellSet X) (fun c => pairRows d X U t.2.1 t'.2.1 P c)
      (hrows _ _) (hC _ _) _ ?_]
    · refine Finset.sum_congr rfl fun cp _ => ?_
      exact Finset.sum_comm
    · intro p hp hne
      obtain ⟨cq, -, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨q, hq, hne''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (missingPairDeletionTerm_ne_zero_rows hp (mem_pairRows.1 hq).1 hne'').1
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cp _ => ?_)
  exact Finset.abs_sum_le_sum_abs _ _

end B0198.Moment
