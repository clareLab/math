module

public import B0176.Valuation.CommonDivisor

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}
  (P : Mat (Series K X) m r)

theorem exists_factorization_of_bounded (hb : BoundedBallChainsIntersect v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hP : ∀ u, P *ᵥ u = 0 → u = 0)
    {n : ℕ} (hI : InterpolationOver Γ (ℕ ⊕ X))
    (h : Fin n → Fin r → Series K X) (hh : ∀ k, h k ∈ integralPreimage v P) :
    ∃ (G : Mat (Series K X) r r) (D : Fin n → Fin r → Series K X),
      (∀ j, (fun i => G i j) ∈ integralPreimage v P) ∧ (∀ k, h k = G *ᵥ D k) ∧
      (∀ k j, IsIntegral v (D k j)) ∧
      ∀ g : Fin r → Series K X, G *ᵥ g = 0 → (∀ j, (∀ k, D k j = 0) → g j = 0) → g = 0 := by
  classical
  choose σ hσ0 hσ1 hσN using exists_simultaneous_lift P hb hsurj hP
  let S : Mat (Series K X) r r := Matrix.of fun i j => σ j i
  have hstep : ∀ y ∈ integralPreimage v P, ∃ dd : Fin r → K,
      (∀ j, dd j ∈ leadingIdeal v P j) ∧ coeffVec y [] = coeffMatrix S [] *ᵥ dd ∧
      ∀ x, (fun i => rightQuotient x ((y - S *ᵥ fun j => C (dd j)) i)) ∈ integralPreimage v P := by
    intro y hy
    obtain ⟨dd, hdd1, -, hdd3, hdd4⟩ := exists_elimination P σ hσ0
      (fun j _ => hσ1 j) hσN r 0 (zero_add _) y hy
      (fun _ h => absurd h (Nat.not_lt_zero _))
    refine ⟨dd, hdd1, ?_, fun x => rightQuotient_mem hdd3 hdd4 x⟩
    rw [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at hdd4
    exact hdd4
  have hfk : ∀ k, ∃ f : Fin r → Series K X, h k = S *ᵥ f ∧
      ∀ w, ∀ j, coeffVec f w j ∈ leadingIdeal v P j := fun k =>
    exists_eq_mulVec_of_forall _ S (fun dd => ∀ j, dd j ∈ leadingIdeal v P j) hstep (hh k)
  choose fk hfk1 hfk2 using hfk
  have hzero : ∀ j, ¬ (∃ g ∈ leadingIdeal v P j, g ≠ 0) → ∀ k, fk k j = 0 := by
    intro j hj k
    ext w
    rw [coeff_zero]
    by_contra hne
    exact hj ⟨_, hfk2 k w j, hne⟩
  have ha : ∀ j, ∃ a ∈ leadingIdeal v P j,
      (a = 0 → ∀ k, fk k j = 0) ∧ ∀ k w, v a ≤ v ((fk k j).coeff w) := by
    intro j
    by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
    · obtain ⟨a, haI, ha0, hdiv⟩ := exists_common_divisor_of_lift P hsurj hP hI j hj
        (σ j) (hσ0 j) (hσ1 j) (hσN j) (fun t : Fin n × List X => (fk t.1 j).coeff t.2)
        (fun t => hfk2 t.1 t.2 j)
      exact ⟨a, haI, fun h0 => absurd h0 ha0, fun k w => hdiv (k, w)⟩
    · exact ⟨0, mem_leadingIdeal_zero P j, fun _ => hzero j hj,
        fun k w => by rw [hzero j hj k, coeff_zero]⟩
  choose a haI ha0 hadiv using ha
  let G : Mat (Series K X) r r := Matrix.of fun i j => σ j i * C (a j)
  let D : Fin n → Fin r → Series K X := fun k j => fk k j * C (a j)⁻¹
  refine ⟨G, D, fun j => hσN j _ (haI j), fun k => ?_, fun k j w => ?_, fun g hg hsupp => ?_⟩
  · rw [hfk1 k]
    funext i
    simp only [Matrix.mulVec, dotProduct, G, D, S, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha' : a j = 0
    · simp [ha0 j ha' k]
    · rw [mul_assoc, C_mul_mul_C_inv ha']
  · show (fk k j * C (a j)⁻¹).coeff w ∈ integer v
    rw [coeff_mul_C]
    by_cases ha' : a j = 0
    · rw [ha0 j ha' k, coeff_zero, zero_mul]
      exact (integer v).zero_mem
    exact (mul_inv_mem_integer_iff ha').mpr (hadiv j k w)
  · let g' : Fin r → Series K X := fun j => C (a j) * g j
    have hS : S *ᵥ g' = 0 := by
      rw [← hg]
      funext i
      simp only [Matrix.mulVec, dotProduct, S, G, g', Matrix.of_apply, mul_assoc]
    have htri : (coeffMatrix S []).IsLowerTriangular := fun i j hij =>
      hσ0 j i (OrderDual.toDual_lt_toDual.mp hij)
    have hdet : (coeffMatrix S []).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ htri]
      simp [coeffMatrix, S, hσ1]
    have hg' := eq_zero_of_mulVec_eq_zero S
      (fun dd hdd => Matrix.eq_zero_of_mulVec_eq_zero hdet hdd) hS
    funext j
    by_cases ha' : a j = 0
    · exact hsupp j (fun k => by simp [D, ha0 j ha' k])
    have := congrFun hg' j
    simp only [g', Pi.zero_apply] at this
    rw [Pi.zero_apply, ← C_inv_mul_C_mul ha' (g j), this, mul_zero]

end B0176.Series
