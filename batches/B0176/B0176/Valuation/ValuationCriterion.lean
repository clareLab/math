module

public import B0176.Valuation.CountableFactorization
public import B0176.Valuation.EliminationPath

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

namespace Series

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

theorem exists_multiplier_of_elimination {σ : Fin r → Column K X r}
    {y : Fin r → Series K X} (he : ∀ w : List X,
      Elimination P v (fun j _ => σ j) (w.length * r)
        (residualAt y (fun j _ => σ j) w) r) :
    ∃ f, y = (Matrix.of fun i j => ofCoeffs (σ j) i) *ᵥ f ∧
      ∀ w j, (f j).coeff w ∈ leadingIdeal v P j ∧ IntegralMultiple P v (σ j) ((f j).coeff w) := by
  let x : LiftFamily K X r := fun j _ => σ j
  let M := Set.range (residualAt y x)
  let S : Mat (Series K X) r r := Matrix.of fun i j => ofCoeffs (σ j) i
  have hy : y ∈ M := ⟨[], by rw [residualAt]⟩
  refine exists_eq_mulVec_of_forall M S (Admissible P v x 0) ?_ hy
  rintro _ ⟨w, rfl⟩
  obtain ⟨d, hd, -, hd'⟩ := (he w).2.2
  have hd'' : eliminate x (w.length * r) (residualAt y x w) r =
      residualAt y x w - S *ᵥ fun j => C (d j) := hd'
  refine ⟨d, hd, ?_, fun a => ⟨a :: w, ?_⟩⟩
  · have h0 : coeffVec (eliminate x (w.length * r) (residualAt y x w) r) [] = 0 :=
      (he w).constant_zero
    rwa [hd'', coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at h0
  · rw [residualAt, hd'']

theorem exists_integral_multiplier [Countable X] (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hI : InterpolationOver Γ ℕ) (hP : ∀ u, P *ᵥ u = 0 → u = 0) {j : Fin r}
    {s : Column K X r} {n : ℕ} (f : Fin n → Series K X)
    (hf : ∀ k w, (f k).coeff w ∈ leadingIdeal v P j ∧ IntegralMultiple P v s ((f k).coeff w)) :
    ∃ a : K, IntegralMultiple P v s a ∧
      (a = 0 → ∀ k, f k = 0) ∧ ∀ k w, v a ≤ v ((f k).coeff w) := by
  by_cases hn : ∃ k w, (f k).coeff w ≠ 0
  · obtain ⟨k, w, hkw⟩ := hn
    obtain ⟨β, hβ⟩ := leadingIdeal_lower_bound (v := v) P hP j
    obtain ⟨sA, hA⟩ := exists_surjective_nat (Option (Fin m × List X))
    obtain ⟨sB, hB⟩ := exists_surjective_nat (Option (Fin n × List X))
    let p : Fin m × List X → K := fun e => evalForm (coeffForm P e.2 e.1) s
    obtain ⟨a, ha, hp, hd⟩ := exists_intermediate_value hsurj
      (hI.interpolationBetween sA hA sB hB) p (fun e => (f e.1).coeff e.2) (β := β) hkw (by
        intro b hb
        have h : b ∈ leadingIdeal v P j ∧ IntegralMultiple P v s b := by
          rcases hb with rfl | ⟨e, rfl⟩
          · exact hf k w
          · exact hf e.1 e.2
        exact ⟨hβ b h.1, fun i => integralMultiple_iff.mp h.2 i.1 i.2⟩)
    exact ⟨a, integralMultiple_iff.mpr (fun i z => hp (i, z)),
      fun h => absurd h ha, fun i z => hd (i, z)⟩
  · push Not at hn
    exact ⟨0, integralMultiple_iff.mpr (fun _ _ => by rw [mul_zero]; exact (integer v).zero_mem),
      fun _ k => by ext w; exact hn k w, fun k w => by rw [hn]⟩

theorem integralFactorization_of_countable [Countable X] [Nonempty X]
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : InterpolationOver Γ ℕ) (hn : NestedBallsCondition v) :
    IntegralFactorization v X := by
  intro m r n P hP h hh
  obtain ⟨σ, hσ, he⟩ := exists_simultaneous_elimination hsurj hI hn hP h hh
  let S : Mat (Series K X) r r := Matrix.of fun i j => ofCoeffs (σ j) i
  choose fk hfk1 hfk2 using fun k => exists_multiplier_of_elimination (he k)
  choose a haI ha0 hadiv using fun j => exists_integral_multiplier hsurj hI hP
    (j := j) (s := σ j) (fun k => fk k j) (fun k w => hfk2 k w j)
  let G : Mat (Series K X) r r := Matrix.of fun i j => ofCoeffs (σ j) i * C (a j)
  let D : Fin n → Fin r → Series K X := fun k j => fk k j * C (a j)⁻¹
  refine ⟨G, D, fun j => haI j, fun k => ?_, fun k j w => ?_, fun g hg hsupp => ?_⟩
  · rw [hfk1 k]
    funext i
    simp only [Matrix.mulVec, dotProduct, G, D, Matrix.of_apply]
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
      (hσ j).1 i (OrderDual.toDual_lt_toDual.mp hij)
    have hdet : (coeffMatrix S []).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ htri]
      have hdiag : ∀ i, coeffMatrix S [] i i = 1 := fun i => (hσ i).2
      simp [hdiag]
    have hg' := eq_zero_of_mulVec_eq_zero S
      (fun dd hdd => Matrix.eq_zero_of_mulVec_eq_zero hdet hdd) hS
    funext j
    by_cases ha' : a j = 0
    · exact hsupp j (fun k => by simp [D, ha0 j ha' k])
    have := congrFun hg' j
    simp only [g', Pi.zero_apply] at this
    rw [Pi.zero_apply, ← C_inv_mul_C_mul ha' (g j), this, mul_zero]

end Series

theorem countableFactorization : CountableFactorization.{u, v, w} := by
  intro K _ Γ _ _ _ _ v hsurj hI hn _ X _ _
  exact Series.integralFactorization_of_countable hsurj hI hn

theorem valuationCriterion : Statements.ValuationCriterion.{u, v, w} :=
  valuationCriterion_of countableFactorization

end B0176
