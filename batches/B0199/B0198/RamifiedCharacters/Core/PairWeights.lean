module

public import B0198.RamifiedCharacters.Core.PairDeletionTerms
public import B0198.RamifiedCharacters.Core.PairInsertion
public import B0198.RamifiedCharacters.Core.RegularSupportSwap
public import B0198.RamifiedCharacters.Core.SmallRankInsertion
public import B0198.RamifiedCharacters.Core.FullCountReduction

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem real_sign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [zmod_two_one_add_one]

theorem prod_subtype_subtype {β M : Type} [CommMonoid M] (s : Finset β) (Q : Set β)
    [DecidablePred (· ∈ Q)] {F : Fintype {x : ↥s // x.1 ∈ Q}} (f : β → M) :
    ∏ i ∈ @Finset.univ _ F, f i.1.1 = ∏ x ∈ s.filter (· ∈ Q), f x := by
  rw [Finset.prod_filter, ← Finset.prod_coe_sort s, ← Finset.prod_filter]
  exact (Finset.prod_subtype _ (fun x => by simp) (fun x : ↥s => f x.1)).symm

theorem cellLogLog_of_large {F : Type} [Field F] [NumberField F] {X : ℕ} {p : PrimeIdeal F}
    (hp : Real.exp (bOf X ^ 8) < primeNorm p) :
    cellLogLog X p = Real.log (Real.log (Real.exp (bOf X ^ 8) *
      (1 + Real.exp (-bOf X)) ^ cellIndex X p)) := by
  simp only [cellLogLog]
  exact ite_eq_right (not_le.2 hp)

variable {D : Datum}

open scoped Classical in
theorem prod_largePosition_insertPair (d : LowDatum D) (X : ℕ) {U : Finset (PrimeIdeal D.F)}
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (hreal : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑(insert p (insert q U)))
    (hpZ : Real.exp (bOf X ^ 8) < primeNorm p) (hqZ : Real.exp (bOf X ^ 8) < primeNorm q) :
    ∏ i : LargePosition D X (supportTwist D (insert p (insert q U))),
        (annihilatorCard d i.1.1 : ℝ) =
      annihilatorCard d p * annihilatorCard d q *
        ∏ x ∈ U.filter (fun x => Real.exp (bOf X ^ 8) < primeNorm x),
          (annihilatorCard d x : ℝ) := by
  rw [prod_subtype_subtype (oddSupportFinset D _) (largePrimes D X _)
    (fun x => (annihilatorCard d x : ℝ)), oddSupportFinset_supportTwist hreal]
  have e : (insert p (insert q U)).filter
      (· ∈ largePrimes D X (supportTwist D (insert p (insert q U)))) =
      insert p (insert q (U.filter fun x => Real.exp (bOf X ^ 8) < primeNorm x)) := by
    ext x
    rw [largePrimes_supportTwist hreal X]
    simp only [Finset.mem_filter, Finset.mem_insert, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, -, hxZ⟩
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, hxZ⟩)
    · rintro (h | h | ⟨h, hxZ⟩)
      · subst h
        exact ⟨Or.inl rfl, Or.inl rfl, hpZ⟩
      · subst h
        exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), hqZ⟩
      · exact ⟨Or.inr (Or.inr h), Or.inr (Or.inr h), hxZ⟩
  have hp' : p ∉ insert q (U.filter fun x => Real.exp (bOf X ^ 8) < primeNorm x) := by
    rw [Finset.mem_insert, Finset.mem_filter]
    rintro (h | ⟨h, -⟩)
    · exact hpq h
    · exact hp h
  have hq' : q ∉ U.filter fun x => Real.exp (bOf X ^ 8) < primeNorm x := by
    rw [Finset.mem_filter]
    rintro ⟨h, -⟩
    exact hq h
  rw [e, Finset.prod_insert hp', Finset.prod_insert hq', mul_assoc]

def rowFactor (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (m : ↥U → Residue D d.lattice 1 × ZMod 2)
    (l : ↥U → (Residue D d.lattice 1 →+ ZMod 2)) (s : Residue D d.lattice 1 × ZMod 2)
    (k : Residue D d.lattice 1 →+ ZMod 2) (x : PrimeIdeal D.F) : ℝ :=
  (if insertTerm d zS U m l s k x = 0 then (1 : ℝ) else -1) / annihilatorCard d x

theorem abs_rowFactor_le (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (m : ↥U → Residue D d.lattice 1 × ZMod 2)
    (l : ↥U → (Residue D d.lattice 1 →+ ZMod 2)) (s : Residue D d.lattice 1 × ZMod 2)
    (k : Residue D d.lattice 1 →+ ZMod 2) (x : PrimeIdeal D.F) :
    |rowFactor d zS U m l s k x| ≤ 1 := by
  unfold rowFactor
  have h1 : (1 : ℝ) ≤ annihilatorCard d x := by exact_mod_cast annihilatorCard_pos d x
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le h1), div_le_one (zero_lt_one.trans_le h1)]
  split_ifs <;> simp [h1]

open scoped Classical in
def pairWeight (d : LowDatum D) (X : ℕ) (Dstar : ℝ) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) : ℝ :=
  if h : p ∉ U ∧ q ∉ U ∧ p ≠ q then
    if insert p (insert q U) ∈ regularSupports D X then
      B0198.Sums.indicator (SmallRank' D X (supportTwist D (insert p (insert q U)))) *
        ((if FullCondition d zS U (fun x => Real.exp (bOf X ^ 8) < primeNorm x) t.1 t.2.1 t.2.2
              (fun y => sectionExtended d p t.2.1 (selPhi D.L y.1))
              (fun y => sectionExtended d q t.2.2 (selPhi D.L y.1)) ∧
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

theorem abs_ite_sign_le (A B : Prop) (iA : Decidable A) (iB : Decidable B) :
    |@ite ℝ A iA (@ite ℝ B iB 1 (-1)) 0| ≤ 1 := by
  split_ifs <;> simp

open scoped Classical in
theorem abs_pairWeight_le (d : LowDatum D) (X : ℕ) (Dstar : ℝ) (U : Finset (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) :
    |pairWeight d X Dstar U zS t t' p q| ≤ 1 := by
  unfold pairWeight
  have hP : (1 : ℝ) ≤ ∏ x ∈ U.filter (fun x => Real.exp (bOf X ^ 8) < primeNorm x),
      (annihilatorCard d x : ℝ) :=
    Finset.one_le_prod₀ fun x _ => by exact_mod_cast annihilatorCard_pos d x
  have hP0 := zero_lt_one.trans_le hP
  by_cases h : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · simp only [dite_eq_left h]
    by_cases hreg : insert p (insert q U) ∈ regularSupports D X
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

end B0198.Moment
