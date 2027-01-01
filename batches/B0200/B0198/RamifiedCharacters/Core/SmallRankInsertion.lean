module

public import B0198.RamifiedCharacters.Core.OffMatchingOn
public import B0198.RamifiedCharacters.Core.PairDeletion

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

variable {D : Datum}

theorem smallPrimes_supportTwist {U : Finset (PrimeIdeal D.F)}
    (h : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑U) (X : ℕ) :
    smallPrimes D X (supportTwist D U) =
      {p | p ∈ U ∧ primeNorm p ≤ Real.exp (bOf X ^ 8)} := by
  unfold smallPrimes
  rw [oddSupport_supportTwist h]
  rfl

open scoped Classical in
theorem small_insertPair {U : Finset (PrimeIdeal D.F)} {p q : PrimeIdeal D.F} {Z : ℝ}
    (hp : Z < primeNorm p) (hq : Z < primeNorm q) :
    {x | x ∈ insert p (insert q U) ∧ primeNorm x ≤ Z} = {x | x ∈ U ∧ primeNorm x ≤ Z} := by
  ext x
  constructor
  · rintro ⟨hx, hxZ⟩
    refine ⟨mem_of_mem_insert_insert hx (fun e => ?_) (fun e => ?_), hxZ⟩
    · rw [e] at hxZ
      exact absurd hxZ (not_le.2 hp)
    · rw [e] at hxZ
      exact absurd hxZ (not_le.2 hq)
  · rintro ⟨hx, hxZ⟩
    exact ⟨mem_insert_insert_of_mem hx, hxZ⟩

open scoped Classical in
theorem forall_large_insertPair_iff {U : Finset (PrimeIdeal D.F)} {p q : PrimeIdeal D.F}
    {Z : ℝ} (hp : Z < primeNorm p) (hq : Z < primeNorm q) (H : PrimeIdeal D.F → Prop) :
    (∀ i ∈ {x | x ∈ insert p (insert q U) ∧ Z < primeNorm x}, H i) ↔
      H p ∧ H q ∧ ∀ i ∈ U, Z < primeNorm i → H i := by
  constructor
  · intro h
    exact ⟨h p ⟨Finset.mem_insert_self p _, hp⟩,
      h q ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self q U), hq⟩,
      fun i hi hiZ => h i ⟨mem_insert_insert_of_mem hi, hiZ⟩⟩
  · rintro ⟨h1, h2, h3⟩ i ⟨hi, hiZ⟩
    by_cases hip : i = p
    · rw [hip]
      exact h1
    · by_cases hiq : i = q
      · rw [hiq]
        exact h2
      · exact h3 i (mem_of_mem_insert_insert hi hip hiq) hiZ

open scoped Classical in
theorem smallRank'_insertPair_congr (X : ℕ) (U : Finset (PrimeIdeal D.F))
    {p q p₀ q₀ : PrimeIdeal D.F}
    (hU : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑(insert p (insert q U)))
    (hU₀ : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑(insert p₀ (insert q₀ U)))
    (hp : Real.exp (bOf X ^ 8) < primeNorm p) (hq : Real.exp (bOf X ^ 8) < primeNorm q)
    (hp₀ : Real.exp (bOf X ^ 8) < primeNorm p₀) (hq₀ : Real.exp (bOf X ^ 8) < primeNorm q₀)
    (hrec : ∀ d : LowDatum D, HasReferencePair d →
      (IsSplitIn (referenceField d) p ↔ IsSplitIn (referenceField d) p₀) ∧
      (IsSplitIn (referenceField d) q ↔ IsSplitIn (referenceField d) q₀) ∧
      ∀ (s : Residue D d.lattice 1), ∀ x ∈ U,
        sectionV d p s (selPhi D.L x) = sectionV d p₀ s (selPhi D.L x) ∧
        sectionV d q s (selPhi D.L x) = sectionV d q₀ s (selPhi D.L x)) :
    SmallRank' D X (supportTwist D (insert p (insert q U))) ↔
      SmallRank' D X (supportTwist D (insert p₀ (insert q₀ U))) := by
  unfold SmallRank'
  rw [smallPrimes_supportTwist hU, smallPrimes_supportTwist hU₀, largePrimes_supportTwist hU,
    largePrimes_supportTwist hU₀, small_insertPair hp hq, small_insertPair hp₀ hq₀]
  refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun l =>
    imp_congr_right fun _ => imp_congr_left ?_
  obtain ⟨hsp, hsq, hsec⟩ := hrec d hd
  rw [forall_large_insertPair_iff hp hq, forall_large_insertPair_iff hp₀ hq₀]
  have hfin : ∀ (i i₀ : PrimeIdeal D.F), (∀ s : Residue D d.lattice 1, ∀ x ∈ U,
      sectionV d i s (selPhi D.L x) = sectionV d i₀ s (selPhi D.L x)) →
      ∀ s : Residue D d.lattice 1,
        ∑ᶠ t ∈ {x | x ∈ U ∧ primeNorm x ≤ Real.exp (bOf X ^ 8)},
            l t (sectionV d i s (selPhi D.L t)) =
          ∑ᶠ t ∈ {x | x ∈ U ∧ primeNorm x ≤ Real.exp (bOf X ^ 8)},
            l t (sectionV d i₀ s (selPhi D.L t)) := fun i i₀ hi s =>
    finsum_mem_congr rfl fun t ht => by rw [hi s t ht.1]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [hsp]
    exact imp_congr_right fun _ => forall_congr' fun s => by
      rw [hfin p p₀ (fun s x hx => (hsec s x hx).1) s]
  · rw [hsq]
    exact imp_congr_right fun _ => forall_congr' fun s => by
      rw [hfin q q₀ (fun s x hx => (hsec s x hx).2) s]

end B0198.Moment
