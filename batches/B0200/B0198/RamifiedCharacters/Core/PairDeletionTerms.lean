module

public import B0198.RamifiedCharacters.Core.SupportPairSums
public import B0198.RamifiedCharacters.Core.PairDeletionFibres
public import B0198.RamifiedCharacters.Core.PairTransport

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem abs_sum_sum_sum_le {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    |∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c| ≤ ∑ c ∈ u, |∑ a ∈ s, ∑ b ∈ t, f a b c| := by
  have e : ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
    calc _ = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [e]
  exact Finset.abs_sum_le_sum_abs _ _

variable {D : Datum}

open scoped Classical in
def pairDeletionTerm (d : LowDatum D) (X : ℕ) (Dstar : ℝ) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) : ℝ :=
  if h : p ∉ U ∧ q ∉ U ∧ p ≠ q then
    if insert p (insert q U) ∈ regularSupports D X then
      B0198.Sums.indicator (SmallRank' D X (supportTwist D (insert p (insert q U)))) *
        ((if (insertPairEquiv U h.1 h.2.1 h.2.2).symm t ∈ fullLabelsOn d (insert p (insert q U))
              (largePrimes D X (supportTwist D (insert p (insert q U)))) zS ∧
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
theorem supportPairTerm_eq_sum_pairDeletionTerm (d : LowDatum D)
    (hS : IsEnlargedSet D (enlargedSet D)) (X : ℕ) (Dstar : ℝ) (U : Finset (PrimeIdeal D.F))
    (p q : PrimeIdeal D.F) :
    (if p ∉ U ∧ q ∉ U ∧ p ≠ q ∧ insert p (insert q U) ∈ (regularSupports_finite (D := D) X).toFinset
      then supportPairTerm d hS X Dstar (insert p (insert q U)) p q else 0) =
      ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
        ∑ t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
            (Residue D d.lattice 1 × ZMod 2),
          ∑ t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
            (Residue D d.lattice 1 →+ ZMod 2),
            pairDeletionTerm d X Dstar U zS t t' p q := by
  by_cases h : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · by_cases hreg : insert p (insert q U) ∈ regularSupports D X
    · rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, (Set.Finite.mem_toFinset _).2 hreg⟩]
      unfold supportPairTerm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun zS _ => ?_
      rw [firstPairTerm_insertPair d X U h.1 h.2.1 h.2.2, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      unfold pairDeletionTerm
      simp only [dite_eq_left h, ite_eq_left hreg]
    · rw [ite_eq_right fun hc => hreg ((Set.Finite.mem_toFinset _).1 hc.2.2.2)]
      symm
      refine Finset.sum_eq_zero fun zS _ => Finset.sum_eq_zero fun t _ =>
        Finset.sum_eq_zero fun t' _ => ?_
      unfold pairDeletionTerm
      simp only [dite_eq_left h, ite_eq_right hreg]
  · rw [ite_eq_right fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩]
    symm
    refine Finset.sum_eq_zero fun zS _ => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun t' _ => ?_
    unfold pairDeletionTerm
    simp only [dite_eq_right h]

open scoped Classical in
theorem supportOffMatching_le_sum_pairDeletion (d : LowDatum D)
    (hS : IsEnlargedSet D (enlargedSet D)) {X : ℕ} (hb : 0 < bOf X) {Dstar : ℝ}
    (hD : 0 < Dstar) :
    ∑ᶠ U ∈ regularSupports D X,
        B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
          ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
            offMatching d X (supportTwist D U) Dstar zS /
              ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) ≤
      ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
        ∑ w ∈ (finite_unramifiedCocycles hS d).toFinset ×ˢ
            (Finset.univ : Finset ((↥U → Residue D d.lattice 1 × ZMod 2) ×
              (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2))) ×ˢ
            (Finset.univ : Finset ((↥U → (Residue D d.lattice 1 →+ ZMod 2)) ×
              (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2))),
          |∑ p ∈ (regularSupports_finite (D := D) X).toFinset.biUnion id,
            ∑ q ∈ (regularSupports_finite (D := D) X).toFinset.biUnion id,
              pairDeletionTerm d X Dstar U w.1 w.2.1 w.2.2 p q| := by
  rw [supportOffMatching_eq_sum_pairs d hS hb hD]
  refine (le_abs_self _).trans ((abs_sum_pairs_le _ _).trans (Finset.sum_le_sum fun U _ => ?_))
  have e : ∀ p q : PrimeIdeal D.F,
      (if p ∉ U ∧ q ∉ U ∧ p ≠ q ∧
          insert p (insert q U) ∈ (regularSupports_finite (D := D) X).toFinset
        then supportPairTerm d hS X Dstar (insert p (insert q U)) p q else 0) =
      ∑ w ∈ (finite_unramifiedCocycles hS d).toFinset ×ˢ
          (Finset.univ : Finset ((↥U → Residue D d.lattice 1 × ZMod 2) ×
            (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2))) ×ˢ
          (Finset.univ : Finset ((↥U → (Residue D d.lattice 1 →+ ZMod 2)) ×
            (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2))),
        pairDeletionTerm d X Dstar U w.1 w.2.1 w.2.2 p q := fun p q => by
    rw [supportPairTerm_eq_sum_pairDeletionTerm, Finset.sum_product]
    exact Finset.sum_congr rfl fun zS _ => (Finset.sum_product Finset.univ Finset.univ
      (fun y => pairDeletionTerm d X Dstar U zS y.1 y.2 p q)).symm
  refine (congrArg abs (Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => e p q)).trans_le ?_
  exact abs_sum_sum_sum_le _ _ _ _

end B0198.Moment
