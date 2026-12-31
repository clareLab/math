module

public import B0198.RamifiedCharacters.Core.MissingOn
public import B0198.RamifiedCharacters.Core.SupportFirstPairs
public import B0198.RamifiedCharacters.Core.PairDeletionTerms
public import B0198.RamifiedCharacters.Matching.MissingOffMatching

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem levelRegularSupports_finite (k X : ℕ) : (levelRegularSupports D k X).Finite :=
  (regularSupports_finite X).subset fun _ hU => hU.1

open scoped Classical in
theorem offMissing_supportTwist_eq_sum (d : LowDatum D) {k X : ℕ} (hb : 0 < bOf X)
    {U : Finset (PrimeIdeal D.F)} (hU : U ∈ levelRegularSupports D k X) {Dstar : ℝ}
    (hD : 0 < Dstar) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) :
    offMissing d k X (supportTwist D U) Dstar zS I v =
      ∑ p ∈ U, ∑ q ∈ U.erase p,
        missingFirstPairTerm d k X U (largePrimes D X (supportTwist D U)) Dstar zS I v p q := by
  rw [offMissing_eq_offMissingOn, oddSupportFinset_supportTwist hU.1.1]
  exact offMissingOn_eq_sum_firstPairTerm d k X U _ hD zS I v
    (cellLogLog_injOn_regularSupports hb hU.1)

open scoped Classical in
def missingPairTerm (d : LowDatum D) (hS : IsEnlargedSet D (enlargedSet D)) (k X : ℕ)
    (Dstar : ℝ) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) (U : Finset (PrimeIdeal D.F))
    (p q : PrimeIdeal D.F) : ℝ :=
  B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
    ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
      missingFirstPairTerm d k X U (largePrimes D X (supportTwist D U)) Dstar zS I v p q /
        ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ)

open scoped Classical in
theorem supportMissing_eq_sum_pairs (d : LowDatum D) (hS : IsEnlargedSet D (enlargedSet D))
    {k X : ℕ} (hb : 0 < bOf X) {Dstar : ℝ} (hD : 0 < Dstar) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) :
    ∑ᶠ U ∈ levelRegularSupports D k X,
        B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
          ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
            offMissing d k X (supportTwist D U) Dstar zS I v /
              ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) =
      ∑ U ∈ (levelRegularSupports_finite k X).toFinset, ∑ p ∈ U, ∑ q ∈ U.erase p,
        missingPairTerm d hS k X Dstar I v U p q := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (levelRegularSupports_finite k X)]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hU' : U ∈ levelRegularSupports D k X := (Set.Finite.mem_toFinset _).1 hU
  unfold missingPairTerm
  simp only [offMissing_supportTwist_eq_sum d hb hU' hD, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_comm)

open scoped Classical in
theorem missingFirstPairTerm_eq_sum_fun (d : LowDatum D) (k X : ℕ)
    (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (p q : PrimeIdeal D.F) :
    missingFirstPairTerm d k X P Q Dstar zS I v p q =
      ∑ m : P → Residue D d.lattice 1 × ZMod 2, ∑ l : P → (Residue D d.lattice 1 →+ ZMod 2),
        if m ∈ missingLabelsOn d k X P Q zS I v ∧ l ∈ zeroExtendedDualTuples d P Q ∧
            IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q then
          (if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1) else 0 := by
  unfold missingFirstPairTerm
  have e : (Set.toFinite (missingLabelsOn d k X P Q zS I v)).toFinset =
      Finset.univ.filter (· ∈ missingLabelsOn d k X P Q zS I v) := by
    ext m
    simp
  rw [e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ missingLabelsOn d k X P Q zS I v
  · rw [ite_eq_left hm, Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ (zeroExtendedDualTuples d P Q))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      by_cases hf : IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q
      · rw [ite_eq_left hf, ite_eq_left (And.intro hm (And.intro hl hf))]
      · rw [ite_eq_right hf, ite_eq_right (fun h : _ ∧ _ ∧ _ => hf h.2.2)]
    · intro l _ hl
      rw [ite_eq_right (fun h : _ ∧ _ ∧ _ => hl h.2.1)]
  · rw [ite_eq_right hm]
    exact (Finset.sum_eq_zero fun l _ => ite_eq_right (fun h : _ ∧ _ ∧ _ => hm h.1)).symm

open scoped Classical in
theorem missingFirstPairTerm_insertPair (d : LowDatum D) (k X : ℕ)
    (U : Finset (PrimeIdeal D.F)) {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U)
    (hpq : p ≠ q) (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) :
    missingFirstPairTerm d k X (insert p (insert q U)) Q Dstar zS I v p q =
      ∑ t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
          (Residue D d.lattice 1 × ZMod 2),
        ∑ t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
          (Residue D d.lattice 1 →+ ZMod 2),
        if (insertPairEquiv U hp hq hpq).symm t ∈
              missingLabelsOn d k X (insert p (insert q U)) Q zS I v ∧
            (insertPairEquiv U hp hq hpq).symm t' ∈
              zeroExtendedDualTuples d (insert p (insert q U)) Q ∧
            IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U)) Q Dstar
              ((insertPairEquiv U hp hq hpq).symm t)
              ((insertPairEquiv U hp hq hpq).symm t')) p q then
          (if ∑ x, (insertPairEquiv U hp hq hpq).symm t' x
              (secondValueOn d zS x ((insertPairEquiv U hp hq hpq).symm t)) = 0 then (1 : ℝ)
            else -1) else 0 := by
  rw [missingFirstPairTerm_eq_sum_fun, sum_fun_insertPair U hp hq hpq]
  exact Finset.sum_congr rfl fun t _ => sum_fun_insertPair U hp hq hpq _

open scoped Classical in
def missingPairDeletionTerm (d : LowDatum D) (k X : ℕ) (Dstar : ℝ) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) : ℝ :=
  if h : p ∉ U ∧ q ∉ U ∧ p ≠ q then
    if insert p (insert q U) ∈ levelRegularSupports D k X then
      B0198.Sums.indicator (SmallRank' D X (supportTwist D (insert p (insert q U)))) *
        ((if (insertPairEquiv U h.1 h.2.1 h.2.2).symm t ∈ missingLabelsOn d k X
              (insert p (insert q U)) (largePrimes D X (supportTwist D (insert p (insert q U))))
                zS I v ∧
            (insertPairEquiv U h.1 h.2.1 h.2.2).symm t' ∈ zeroExtendedDualTuples d
              (insert p (insert q U)) (largePrimes D X (supportTwist D (insert p (insert q U)))) ∧
            IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
              (largePrimes D X (supportTwist D (insert p (insert q U)))) Dstar
              ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t)
              ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t')) p q then
          (if ∑ x, (insertPairEquiv U h.1 h.2.1 h.2.2).symm t' x
              (secondValueOn d zS x ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t)) = 0 then
            (1 : ℝ) else -1) else 0) /
          ∏ i : LargePosition D X (supportTwist D (insert p (insert q U))),
            (annihilatorCard d i.1.1 : ℝ))
    else 0
  else 0

open scoped Classical in
theorem missingPairTerm_eq_sum_pairDeletionTerm (d : LowDatum D)
    (hS : IsEnlargedSet D (enlargedSet D)) (k X : ℕ) (Dstar : ℝ) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (U : Finset (PrimeIdeal D.F)) (p q : PrimeIdeal D.F) :
    (if p ∉ U ∧ q ∉ U ∧ p ≠ q ∧
        insert p (insert q U) ∈ (levelRegularSupports_finite (D := D) k X).toFinset
      then missingPairTerm d hS k X Dstar I v (insert p (insert q U)) p q else 0) =
      ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
        ∑ t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
            (Residue D d.lattice 1 × ZMod 2),
          ∑ t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
            (Residue D d.lattice 1 →+ ZMod 2),
            missingPairDeletionTerm d k X Dstar I v U zS t t' p q := by
  by_cases h : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · by_cases hreg : insert p (insert q U) ∈ levelRegularSupports D k X
    · rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, (Set.Finite.mem_toFinset _).2 hreg⟩]
      unfold missingPairTerm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun zS _ => ?_
      rw [missingFirstPairTerm_insertPair d k X U h.1 h.2.1 h.2.2, Finset.sum_div,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      unfold missingPairDeletionTerm
      simp only [dite_eq_left h, ite_eq_left hreg]
    · rw [ite_eq_right fun hc => hreg ((Set.Finite.mem_toFinset _).1 hc.2.2.2)]
      symm
      refine Finset.sum_eq_zero fun zS _ => Finset.sum_eq_zero fun t _ =>
        Finset.sum_eq_zero fun t' _ => ?_
      unfold missingPairDeletionTerm
      simp only [dite_eq_left h, ite_eq_right hreg]
  · rw [ite_eq_right fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩]
    symm
    refine Finset.sum_eq_zero fun zS _ => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun t' _ => ?_
    unfold missingPairDeletionTerm
    simp only [dite_eq_right h]

open scoped Classical in
theorem supportMissing_le_sum_pairDeletion (d : LowDatum D)
    (hS : IsEnlargedSet D (enlargedSet D)) {k X : ℕ} (hb : 0 < bOf X) {Dstar : ℝ}
    (hD : 0 < Dstar) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) :
    ∑ᶠ U ∈ levelRegularSupports D k X,
        B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
          ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
            offMissing d k X (supportTwist D U) Dstar zS I v /
              ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) ≤
      ∑ U ∈ (triplesAfterDeletion
          (levelRegularSupports_finite (D := D) k X).toFinset).image Prod.fst,
        ∑ w ∈ (finite_unramifiedCocycles hS d).toFinset ×ˢ
            (Finset.univ : Finset ((↥U → Residue D d.lattice 1 × ZMod 2) ×
              (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2))) ×ˢ
            (Finset.univ : Finset ((↥U → (Residue D d.lattice 1 →+ ZMod 2)) ×
              (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2))),
          |∑ p ∈ (levelRegularSupports_finite (D := D) k X).toFinset.biUnion id,
            ∑ q ∈ (levelRegularSupports_finite (D := D) k X).toFinset.biUnion id,
              missingPairDeletionTerm d k X Dstar I v U w.1 w.2.1 w.2.2 p q| := by
  rw [supportMissing_eq_sum_pairs d hS hb hD I v]
  refine (le_abs_self _).trans ((abs_sum_pairs_le _ _).trans (Finset.sum_le_sum fun U _ => ?_))
  have e : ∀ p q : PrimeIdeal D.F,
      (if p ∉ U ∧ q ∉ U ∧ p ≠ q ∧
          insert p (insert q U) ∈ (levelRegularSupports_finite (D := D) k X).toFinset
        then missingPairTerm d hS k X Dstar I v (insert p (insert q U)) p q else 0) =
      ∑ w ∈ (finite_unramifiedCocycles hS d).toFinset ×ˢ
          (Finset.univ : Finset ((↥U → Residue D d.lattice 1 × ZMod 2) ×
            (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2))) ×ˢ
          (Finset.univ : Finset ((↥U → (Residue D d.lattice 1 →+ ZMod 2)) ×
            (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2))),
        missingPairDeletionTerm d k X Dstar I v U w.1 w.2.1 w.2.2 p q := fun p q => by
    rw [missingPairTerm_eq_sum_pairDeletionTerm, Finset.sum_product]
    exact Finset.sum_congr rfl fun zS _ => (Finset.sum_product Finset.univ Finset.univ
      (fun y => missingPairDeletionTerm d k X Dstar I v U zS y.1 y.2 p q)).symm
  refine (congrArg abs (Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => e p q)).trans_le ?_
  exact abs_sum_sum_sum_le _ _ _ _

end B0198.Moment
