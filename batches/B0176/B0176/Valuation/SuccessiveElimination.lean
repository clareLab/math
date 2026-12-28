module

public import B0176.Valuation.IntegralMultiples

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {X : Type w} {r : ℕ}

def liftMatrixAt (x : LiftFamily K X r) (n : ℕ) : Mat (Series K X) r r :=
  Matrix.of fun i j => ofCoeffs (x j (n + j.val)) i

def eliminate (x : LiftFamily K X r) (n : ℕ) (y : Fin r → Series K X) :
    ℕ → Fin r → Series K X
  | 0 => y
  | k + 1 =>
    let z := eliminate x n y k
    if h : k < r then
      let j : Fin r := ⟨k, h⟩
      z - fun i => ofCoeffs (x j (n + k)) i * C ((z j).coeff [])
    else z

theorem eliminate_affine (n : ℕ) {y : LiftFamily K X r → Fin r → Series K X}
    (hy : ∀ i w, SeparatelyAffine n (fun x => (y x i).coeff w)) (k : ℕ) :
    ∀ i w, SeparatelyAffine (n + k) (fun x => (eliminate x n (y x) k i).coeff w) := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    intro i w
    by_cases h : k < r
    · let j : Fin r := ⟨k, h⟩
      simp only [eliminate, dite_eq_left h, Pi.sub_apply, coeff_sub, coeff_mul_C]
      exact (ih i w).succ.sub ((ih j []).mul_entry j (i, w))
    · simp only [eliminate, dite_eq_right h]
      exact (ih i w).succ

variable {m : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

def Admissible (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ))
    (x : LiftFamily K X r) (n : ℕ) (d : Fin r → K) : Prop :=
  ∀ j, d j ∈ leadingIdeal v P j ∧ IntegralMultiple P v (x j (n + j.val)) (d j)

def Elimination (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ))
    (x : LiftFamily K X r) (n : ℕ) (y : Fin r → Series K X) (k : ℕ) : Prop :=
  let z := eliminate x n y k
  z ∈ integralPreimage v P ∧ ConstantsVanish k (coeffs z) ∧
    ∃ d : Fin r → K, Admissible P v x n d ∧ (∀ j : Fin r, k ≤ j.val → d j = 0) ∧
      z = y - liftMatrixAt x n *ᵥ fun j => C (d j)

theorem Elimination.succ {x : LiftFamily K X r} {n k : ℕ} {y : Fin r → Series K X}
    (h : Elimination P v x n y k) (hk : k < r)
    (hs : Normalized ⟨k, hk⟩ (x ⟨k, hk⟩ (n + k)))
    (ha : IntegralMultiple P v (x ⟨k, hk⟩ (n + k)) ((eliminate x n y k ⟨k, hk⟩).coeff [])) :
    Elimination P v x n y (k + 1) := by
  let j : Fin r := ⟨k, hk⟩
  let z := eliminate x n y k
  let a := (z j).coeff []
  let s := ofCoeffs (x j (n + k))
  obtain ⟨hz, h0, d, hd, hdz, he⟩ := h
  have haI : a ∈ leadingIdeal v P j := ⟨z, hz, h0, rfl⟩
  have he' : eliminate x n y (k + 1) = z - fun i => s i * C a := by
    rw [eliminate, dite_eq_left hk]
  unfold Elimination
  dsimp only
  rw [he']
  refine ⟨sub_mem_integralPreimage hz ha, fun i hi => ?_, ?_⟩
  · change (z i - s i * C a).coeff [] = 0
    rw [coeff_sub, coeff_mul_C]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [show (z i).coeff [] = 0 from h0 i hi, show (s i).coeff [] = 0 from hs.1 i hi,
        zero_mul, sub_zero]
    · rw [show i = j from Fin.ext hi, show (s j).coeff [] = 1 from hs.2, one_mul]
      exact sub_self _
  · let d' := d + Pi.single j a
    have hdj : d j = 0 := hdz j le_rfl
    refine ⟨d', fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hij : i = j
      · subst i
        simp only [d', Pi.add_apply, Pi.single_eq_same, hdj, zero_add]
        exact ⟨haI, ha⟩
      · simp only [d', Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
        exact hd i
    · have hij : i ≠ j := fun h => by subst i; exact Nat.not_succ_le_self k hi
      simp only [d', Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, hdz i (by omega)]
    · have hsum : liftMatrixAt x n *ᵥ (fun i => C (d' i)) =
          (liftMatrixAt x n *ᵥ fun i => C (d i)) + fun i => s i * C a := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, d', C_add, mul_add,
          Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same]
          rfl
        · intro l _ hl
          rw [Pi.single_eq_of_ne hl, C_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [hsum, ← sub_sub, ← he]

end B0176.Series
