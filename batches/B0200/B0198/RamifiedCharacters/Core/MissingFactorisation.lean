module

public import B0198.RamifiedCharacters.Core.MissingSupportPairs
public import B0198.RamifiedCharacters.Core.PairFactorisation

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

open scoped Classical in
theorem mem_levelRegularSupports_insertPair_congr (hS : IsEnlargedSet D (enlargedSet D))
    (k X : ℕ) (U : Finset (PrimeIdeal D.F)) {p q p₀ q₀ : PrimeIdeal D.F} (hp : p ∉ U)
    (hq : q ∉ U) (hpq : p ≠ q) (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀)
    (hpS : p₀ ∉ enlargedSet D) (hqS : q₀ ∉ enlargedSet D)
    (hpZ : Real.exp (bOf X ^ 8) < primeNorm p) (hqZ : Real.exp (bOf X ^ 8) < primeNorm q)
    (hp₀Z : Real.exp (bOf X ^ 8) < primeNorm p₀) (hq₀Z : Real.exp (bOf X ^ 8) < primeNorm q₀)
    (hcp : cellIndex X p₀ = cellIndex X p) (hcq : cellIndex X q₀ = cellIndex X q)
    (hsplit : ∀ K ∈ referenceFields' D, (IsSplitIn K p₀ ↔ IsSplitIn K p) ∧
      (IsSplitIn K q₀ ↔ IsSplitIn K q))
    (hlevel : ∀ K ∈ levelFields' D (k + 1), (IsSplitIn K p₀ ↔ IsSplitIn K p) ∧
      (IsSplitIn K q₀ ↔ IsSplitIn K q))
    (h : insert p (insert q U) ∈ levelRegularSupports D k X) :
    insert p₀ (insert q₀ U) ∈ levelRegularSupports D k X := by
  obtain ⟨h₁, ξ, hreg⟩ := h
  refine ⟨mem_regularSupports_insertPair_congr hS X U hp hq hpq hp₀ hq₀ hpq₀ hpS hqS hpZ hqZ
    hp₀Z hq₀Z hcp hcq hsplit h₁, ξ, ?_⟩
  rw [← image_pairSwapMap U hp hq hpq]
  refine regularSupport_image (pairSwapMap p q p₀ q₀) (injOn_pairSwapMap U hp₀ hq₀ hpq₀)
    (fun x hx => ?_) hreg
  rcases pairSwapMap_cases U hp hq hpq hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h2⟩
  · right
    rw [h2, h1]
    exact ⟨hpZ, hp₀Z, hcp, fun K hK => (hlevel K hK).1⟩
  · right
    rw [h2, h1]
    exact ⟨hqZ, hq₀Z, hcq, fun K hK => (hlevel K hK).2⟩
  · left
    exact h2

def WindowMiss (d : LowDatum D) (k X : ℕ) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1)
    (x : PrimeIdeal D.F) (s : Residue D d.lattice 1 × ZMod 2) : Prop :=
  (I (bOf X)).1 ≤ cellLogLog X x → cellLogLog X x ≤ (I (bOf X)).2 →
    IsSplitIn (levelField d (k + 1)) x → s.1 ≠ v

open scoped Classical in
def missingRowFactor (d : LowDatum D) (k X : ℕ) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (m : ↥U → Residue D d.lattice 1 × ZMod 2)
    (l : ↥U → (Residue D d.lattice 1 →+ ZMod 2)) (s : Residue D d.lattice 1 × ZMod 2)
    (κ : Residue D d.lattice 1 →+ ZMod 2) (x : PrimeIdeal D.F) : ℝ :=
  (if WindowMiss d k X I v x s then (1 : ℝ) else 0) * rowFactor d zS U m l s κ x

open scoped Classical in
theorem abs_missingRowFactor_le (d : LowDatum D) (k X : ℕ) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (m : ↥U → Residue D d.lattice 1 × ZMod 2)
    (l : ↥U → (Residue D d.lattice 1 →+ ZMod 2)) (s : Residue D d.lattice 1 × ZMod 2)
    (κ : Residue D d.lattice 1 →+ ZMod 2) (x : PrimeIdeal D.F) :
    |missingRowFactor d k X I v zS U m l s κ x| ≤ 1 := by
  unfold missingRowFactor
  rw [abs_mul]
  have h := abs_rowFactor_le d zS U m l s κ x
  split_ifs
  · rw [abs_one, one_mul]
    exact h
  · rw [abs_zero, zero_mul]
    exact zero_le_one

open scoped Classical in
def missingPairWeight (d : LowDatum D) (k X : ℕ) (Dstar : ℝ) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) : ℝ :=
  if h : p ∉ U ∧ q ∉ U ∧ p ≠ q then
    if insert p (insert q U) ∈ levelRegularSupports D k X then
      B0198.Sums.indicator (SmallRank' D X (supportTwist D (insert p (insert q U)))) *
        ((if (FullCondition d zS U (fun x => Real.exp (bOf X ^ 8) < primeNorm x) t.1 t.2.1
              t.2.2 (fun y => sectionExtended d p t.2.1 (selPhi D.L y.1))
              (fun y => sectionExtended d q t.2.2 (selPhi D.L y.1)) ∧
              ∀ y : ↥U, Real.exp (bOf X ^ 8) < primeNorm y.1 → WindowMiss d k X I v y.1 (t.1 y)) ∧
            (∀ y : ↥U, (Real.exp (bOf X ^ 8) < primeNorm y.1 →
                ∀ h ∈ frobeniusImage d y.1, t'.1 y h = 0) ∧
              (¬ Real.exp (bOf X ^ 8) < primeNorm y.1 → t'.1 y = 0)) ∧
            IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
              {x | x ∈ insert p (insert q U) ∧ Real.exp (bOf X ^ 8) < primeNorm x} Dstar
              ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t)
              ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t')) p q then
          (if insertConst d zS U t.1 t'.1 = 0 then (1 : ℝ) else -1) else 0) /
          ∏ x ∈ U.filter (fun x => Real.exp (bOf X ^ 8) < primeNorm x),
            (annihilatorCard d x : ℝ))
    else 0
  else 0

theorem ite_mul_div_eq_window (c e mp mq : Prop) (ic : Decidable ((c ∧ mp ∧ mq) ∧ e))
    (ic' : Decidable (c ∧ e)) (ip : Decidable mp) (iq : Decidable mq) (i a b k s x y z : ℝ) :
    i * (@ite ℝ ((c ∧ mp ∧ mq) ∧ e) ic (a * b * k * s) 0 / (x * y * z)) =
      i * (@ite ℝ (c ∧ e) ic' k 0 / z) *
        ((@ite ℝ mp ip 1 0 * (a / x)) * (@ite ℝ mq iq 1 0 * (b / y)) * s) := by
  by_cases hce : c ∧ e
  · by_cases hp : mp
    · by_cases hq : mq
      · rw [ite_eq_left ⟨⟨hce.1, hp, hq⟩, hce.2⟩, ite_eq_left hce, ite_eq_left hp, ite_eq_left hq]
        ring
      · rw [ite_eq_right (fun h' => hq h'.1.2.2), ite_eq_right hq]
        simp
    · rw [ite_eq_right (fun h' => hp h'.1.2.1), ite_eq_right hp]
      simp
  · rw [ite_eq_right (fun h' => hce ⟨h'.1.1, h'.2⟩), ite_eq_right hce]
    simp

open scoped Classical in
theorem missingPairDeletionTerm_eq_mul (d : LowDatum D) (k X : ℕ) (Dstar : ℝ) (I : ℝ → ℝ × ℝ)
    (v : Residue D d.lattice 1) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U)
    (hpq : p ≠ q) (hpZ : Real.exp (bOf X ^ 8) < primeNorm p)
    (hqZ : Real.exp (bOf X ^ 8) < primeNorm q) (hlp : LabelCondition d p t.2.1)
    (hlq : LabelCondition d q t.2.2) (hdp : ∀ h ∈ frobeniusImage d p, t'.2.1 h = 0)
    (hdq : ∀ h ∈ frobeniusImage d q, t'.2.2 h = 0) :
    missingPairDeletionTerm d k X Dstar I v U zS t t' p q =
      missingPairWeight d k X Dstar I v U zS t t' p q *
        (missingRowFactor d k X I v zS U t.1 t'.1 t.2.1 t'.2.1 p *
          missingRowFactor d k X I v zS U t.1 t'.1 t.2.2 t'.2.2 q *
          (if dualLift d t.2.1.1 t'.2.1 (sectionExtended d q t.2.2 (selPhi D.L p)) +
              dualLift d t.2.2.1 t'.2.2 (sectionExtended d p t.2.1 (selPhi D.L q)) = 0 then
            (1 : ℝ) else -1)) := by
  have h : p ∉ U ∧ q ∉ U ∧ p ≠ q := ⟨hp, hq, hpq⟩
  unfold missingPairDeletionTerm missingPairWeight missingRowFactor rowFactor
  simp only [dite_eq_left h]
  by_cases hreg : insert p (insert q U) ∈ levelRegularSupports D k X
  · simp only [ite_eq_left hreg]
    have hreal := hreg.1.1
    rw [prod_largePosition_insertPair d X hp hq hpq hreal hpZ hqZ,
      largePrimes_supportTwist hreal X]
    have hfull := (fullLabelsOn_insertPair_iff d zS U hp hq hpq
      (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t).trans
        ⟨fun h' => h'.2.2, fun h' => ⟨hlp, hlq, h'⟩⟩
    have hm := forall_insertPair_iff U hp hq hpq t fun y s =>
      y ∈ {x | x ∈ insert p (insert q U) ∧ Real.exp (bOf X ^ 8) < primeNorm x} →
        WindowMiss d k X I v y s
    have hmiss : (insertPairEquiv U hp hq hpq).symm t ∈ missingLabelsOn d k X
        (insert p (insert q U))
        {x | x ∈ insert p (insert q U) ∧ Real.exp (bOf X ^ 8) < primeNorm x} zS I v ↔
        (FullCondition d zS U (fun x => Real.exp (bOf X ^ 8) < primeNorm x) t.1 t.2.1 t.2.2
            (fun y => sectionExtended d p t.2.1 (selPhi D.L y.1))
            (fun y => sectionExtended d q t.2.2 (selPhi D.L y.1)) ∧
          ∀ y : ↥U, Real.exp (bOf X ^ 8) < primeNorm y.1 → WindowMiss d k X I v y.1 (t.1 y)) ∧
          WindowMiss d k X I v p t.2.1 ∧ WindowMiss d k X I v q t.2.2 := by
      unfold missingLabelsOn MissesLabelOn
      rw [Set.mem_ofPred_eq, hfull]
      have hm' : (∀ x : ↥(insert p (insert q U)),
          x.1 ∈ {x | x ∈ insert p (insert q U) ∧ Real.exp (bOf X ^ 8) < primeNorm x} →
            WindowMiss d k X I v x.1 ((insertPairEquiv U hp hq hpq).symm t x)) ↔
          WindowMiss d k X I v p t.2.1 ∧ WindowMiss d k X I v q t.2.2 ∧
            ∀ y : ↥U, Real.exp (bOf X ^ 8) < primeNorm y.1 → WindowMiss d k X I v y.1 (t.1 y) :=
        hm.trans ⟨fun ⟨h1, h2, h3⟩ => ⟨h1 ⟨Finset.mem_insert_self p _, hpZ⟩,
          h2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self q U), hqZ⟩,
          fun y hy => h3 y ⟨mem_insert_insert_of_mem y.2, hy⟩⟩,
          fun ⟨h1, h2, h3⟩ => ⟨fun _ => h1, fun _ => h2, fun y hy => h3 y hy.2⟩⟩
      exact (and_congr_right fun _ => hm').trans (by tauto)
    have hdual := (zeroExtendedDualTuples_insertPair_iff d U hp hq hpq
      (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t').trans
        ⟨fun h' => h'.2.2, fun h' => ⟨hdp, hdq, h'⟩⟩
    simp only [hmiss, hdual, sum_secondValueOn_insertPair d zS U hp hq hpq t t', real_sign_add]
    exact ite_mul_div_eq_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [ite_eq_right hreg, zero_mul]

end B0198.Moment
