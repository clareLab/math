module

public import B0176.Valuation.PrincipalImage

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}
  (P : Mat (Series K X) m r)

theorem exists_integral_generators [DenselyOrdered Γ] (hinf : HasInfima Γ)
    (hb : BoundedBallChainsIntersect v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ∀ u, P *ᵥ u = 0 → u = 0) :
    ∃ G : Mat (Series K X) r r, (∀ j, (fun i => G i j) ∈ integralPreimage v P) ∧
      ∀ y ∈ integralPreimage v P, ∃ D, y = G *ᵥ D ∧ ∀ j, IsIntegral v (D j) := by
  classical
  have hex : ∀ j : Fin r, ∃ (a : K) (σ : Fin r → Series K X), a ≠ 0 ∧
      ConstantsVanish j.val (coeffs σ) ∧
      ((∃ g ∈ leadingIdeal v P j, g ≠ 0) → (σ j).coeff [] = 1) ∧
      (∀ g ∈ leadingIdeal v P j, (fun i => σ i * C g) ∈ integralPreimage v P) ∧
      (fun i => σ i * C a) ∈ integralPreimage v P ∧
      ∀ g ∈ leadingIdeal v P j, v a ≤ v g := by
    intro j
    by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
    · obtain ⟨a, ha, ha0, hmin⟩ := exists_least_leadingIdeal P hinf hb hsurj hP j hj
      obtain ⟨u, hu, hu0, hua⟩ := ha
      let σ := fun i => u i * C a⁻¹
      have hσ : ∀ g, v a ≤ v g → (fun i => σ i * C g) ∈ integralPreimage v P := by
        intro g hg i w
        unfold σ
        rw [mulVec_mul_C, mulVec_mul_C, coeff_mul_C, coeff_mul_C, mul_assoc, mul_comm a⁻¹]
        exact (integer v).mul_mem (hu i w) ((mul_inv_mem_integer_iff ha0).mpr hg)
      refine ⟨a, σ, ha0, fun i hi => ?_, fun _ => ?_, fun g hg => hσ g (hmin g hg),
        hσ a le_rfl, hmin⟩
      · change (u i * C a⁻¹).coeff [] = 0
        rw [coeff_mul_C, show (u i).coeff [] = 0 from hu0 i hi, zero_mul]
      · simp only [σ, coeff_mul_C, hua, mul_inv_cancel₀ ha0]
    · have hzero : ∀ a : K, (fun i => (0 : Fin r → Series K X) i * C a) ∈
          integralPreimage v P := by
        intro a
        simp only [Pi.zero_apply, zero_mul]
        exact zero_mem_integralPreimage P
      refine ⟨1, 0, one_ne_zero, fun _ _ => rfl, fun h => absurd h hj,
        fun g _ => hzero g, hzero 1, fun g hg => ?_⟩
      have he : g = 0 := Classical.byContradiction fun h => hj ⟨g, hg, h⟩
      rw [he, v.map_zero]
      exact le_top
  choose a σ ha hσ0 hσ1 hσN hG hmin using hex
  let S : Mat (Series K X) r r := Matrix.of fun i j => σ j i
  let G : Mat (Series K X) r r := Matrix.of fun i j => σ j i * C (a j)
  refine ⟨G, hG, fun y hy => ?_⟩
  have hstep : ∀ z ∈ integralPreimage v P, ∃ d : Fin r → K,
      (∀ j, d j ∈ leadingIdeal v P j) ∧ coeffVec z [] = coeffMatrix S [] *ᵥ d ∧
      ∀ x, (fun i => rightQuotient x ((z - S *ᵥ fun j => C (d j)) i)) ∈ integralPreimage v P := by
    intro z hz
    obtain ⟨d, hd, -, h1, h2⟩ := exists_elimination P σ hσ0 hσ1 hσN r 0 (zero_add _) z hz
      (fun _ h => absurd h (Nat.not_lt_zero _))
    refine ⟨d, hd, ?_, fun x => rightQuotient_mem h1 h2 x⟩
    rw [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at h2
    exact h2
  obtain ⟨f, hf, hI⟩ := exists_eq_mulVec_of_forall _ S
    (fun d => ∀ j, d j ∈ leadingIdeal v P j) hstep hy
  refine ⟨fun j => f j * C (a j)⁻¹, ?_, fun j w => ?_⟩
  · rw [hf]
    funext i
    simp only [Matrix.mulVec, dotProduct, G, S, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, C_mul_mul_C_inv (ha j)]
  · rw [coeff_mul_C]
    exact (mul_inv_mem_integer_iff (ha j)).mpr (hmin j _ (hI w j))

end B0176.Series
