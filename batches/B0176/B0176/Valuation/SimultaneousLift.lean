module

public import B0176.Valuation.IntegralSolution
public import B0176.Valuation.LargeAlphabet

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}
  (P : Mat (Series K X) m r)

theorem integer_mul_iff {a : K} {γ : Γ} (ha : v a = γ) (b : K) :
    b * a ∈ integer v ↔ ((-γ : Γ) : WithTop Γ) ≤ v b := by
  change 0 ≤ v (b * a) ↔ _
  rw [v.map_mul, ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb)
  rw [← hβ, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
  exact neg_le_iff_add_nonneg.symm

theorem leadingIdeal_lower_bound (hP : ∀ u, P *ᵥ u = 0 → u = 0) (j : Fin r) :
    ∃ β : Γ, ∀ a ∈ leadingIdeal v P j, (β : WithTop Γ) ≤ v a := by
  obtain ⟨F, d, hd, hF⟩ := exists_const_bound (v := v) P hP
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hd)
  refine ⟨-β, ?_⟩
  rintro _ ⟨u, hu, _, rfl⟩
  apply (integer_mul_iff hβ.symm _).mp
  rw [mul_comm]
  exact hF _ (integralOn_coeffs hu F) j

def leadingThresholds (v : AddValuation K (WithTop Γ)) (j : Fin r) : Set Γ :=
  {δ | ∃ a ∈ leadingIdeal v P j, v a = (-δ : Γ)}

theorem leadingThresholds_bddAbove (hP : ∀ u, P *ᵥ u = 0 → u = 0) (j : Fin r) :
    BddAbove (leadingThresholds P v j) := by
  obtain ⟨β, hβ⟩ := leadingIdeal_lower_bound (v := v) P hP j
  refine ⟨-β, ?_⟩
  rintro δ ⟨a, ha, he⟩
  have := hβ a ha
  rw [he, WithTop.coe_le_coe] at this
  simpa using neg_le_neg this

theorem exists_lift_of_intersect (j : Fin r)
    (hi : ConstantCosetsIntersect P (leadingThresholds P v j) v) :
    ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧ (σ j).coeff [] = 1 ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
  let T := leadingThresholds P v j
  let d : Fin r → K := Pi.single j 1
  have happ : Approximable P T v 0 (j.val + 1) d := by
    intro δ
    obtain ⟨a, ⟨u, hu, hu0, hua⟩, ha⟩ := δ.property
    have ha0 := ne_zero_of_val_eq ha
    refine ⟨fun i => u i * C a⁻¹, ?_, fun i hi => ?_⟩
    · rw [zero_add, mulVec_mul_C]
      intro i w
      rw [coeff_mul_C, ← neg_neg δ.val, ← integer_mul_iff ha, inv_mul_cancel_right₀ ha0]
      exact hu i w
    · rw [coeff_mul_C]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [show (u i).coeff [] = 0 from hu0 i hi, zero_mul]
        simp [d, ne_of_lt (show i < j from hi)]
      · rw [Fin.ext hi, hua, mul_inv_cancel₀ ha0]
        simp [d]
  obtain ⟨d', hd', hd⟩ := Approximable.complete P hi happ j.isLt
  obtain ⟨σ, hσ, hσ0⟩ := Approximable.exists_solution_bounds P hi hd'
  rw [zero_add] at hσ
  refine ⟨σ, fun i hi => ?_, ?_, fun a ha i w => ?_⟩
  · change (σ i).coeff [] = 0
    rw [hσ0, hd i (Nat.lt_succ_of_lt hi)]
    exact Pi.single_eq_of_ne (ne_of_lt (show i < j from hi)) _
  · rw [hσ0, hd j (Nat.lt_succ_self _)]
    exact Pi.single_eq_same _ _
  · rw [mulVec_mul_C, coeff_mul_C]
    by_cases ha0 : a = 0
    · rw [ha0, mul_zero]
      exact (integer v).zero_mem
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ha0)
    rw [integer_mul_iff hγ.symm]
    exact hσ ⟨-γ, a, ha, by rw [neg_neg, hγ]⟩ i w

theorem exists_simultaneous_lift (hb : BoundedBallChainsIntersect v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hP : ∀ u, P *ᵥ u = 0 → u = 0) (j : Fin r) :
    ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧ (σ j).coeff [] = 1 ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
  exact exists_lift_of_intersect P j (constantCosetsIntersect_of_bounded P
    (leadingThresholds_bddAbove P hP j) hb hsurj)

end B0176.Series
