module

public import B0176.Valuation.RealValueGroup
public import B0176.Valuation.IntegralGenerators

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

namespace Series

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}

theorem exists_integral_span [DenselyOrdered Γ] (hinf : HasInfima Γ)
    (hb : BoundedBallChainsIntersect v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (P : Mat (Series K X) m r) (hP : ∀ u, P *ᵥ u = 0 → u = 0) :
    ∃ (U : Mat (Series (integer v) X) m r) (G : Mat (Series K X) r r),
      U.map (map (Subtype.val : integer v → K)) = P * G ∧
      ∀ {n : ℕ} (A : Mat (Series (integer v) X) m n),
        (∀ t, ∃ y, (fun i => map (Subtype.val : integer v → K) (A i t)) = P *ᵥ y) →
        ∃ D : Mat (Series (integer v) X) r n, A = U * D := by
  obtain ⟨G, hG, hgen⟩ := exists_integral_generators P hinf hb hsurj hP
  let U := liftMatrix (P * G) (mul_isIntegral hG)
  have he : U.map (map (Subtype.val : integer v → K)) = P * G := map_liftMatrix _ _
  refine ⟨U, G, he, fun {n} A h => ?_⟩
  let AK := A.map (map (Subtype.val : integer v → K))
  have hcol : ∀ t, ∃ d : Fin r → Series K X, (fun i => AK i t) = (P * G) *ᵥ d ∧
      ∀ j, IsIntegral v (d j) := by
    intro t
    obtain ⟨y, hy⟩ := h t
    have hN : y ∈ integralPreimage v P := by
      intro i
      rw [← hy]
      exact isIntegral_map _
    obtain ⟨d, hd, hI⟩ := hgen y hN
    rw [hd, Matrix.mulVec_mulVec] at hy
    exact ⟨d, hy, hI⟩
  choose d hd hI using hcol
  let D : Mat (Series K X) r n := Matrix.of fun i t => d t i
  have hD : ∀ i t, IsIntegral v (D i t) := fun i t => hI t i
  refine ⟨liftMatrix D hD, matrix_map_val_injective ?_⟩
  simp only
  rw [matrix_map_val_mul, he, map_liftMatrix]
  refine Matrix.ext fun i t => ?_
  have h1 := congrFun (hd t) i
  simpa [AK, D, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1

theorem innerRanksPreserved_of_bounded [DenselyOrdered Γ] (hinf : HasInfima Γ)
    (hb : BoundedBallChainsIntersect v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ) :
    InnerRanksPreserved v X := by
  intro m n A
  refine le_antisymm ?_ (innerRank_map_le (mapRingHom (integer v).subtype) A)
  let AK := A.map (map (Subtype.val : integer v → K))
  obtain ⟨P, Q, hPQ, hinj⟩ := exists_eq_mul_injective AK
  obtain ⟨U, G, -, hgen⟩ := exists_integral_span hinf hb hsurj P hinj
  obtain ⟨D, hD⟩ := hgen A (fun t => ⟨fun j => Q j t, by
    funext i
    have := congrFun (congrFun hPQ i) t
    simpa [AK, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this⟩)
  exact innerRank_le_of_eq_mul U D hD

theorem isRightCoherent_of_bounded [DenselyOrdered Γ] (hinf : HasInfima Γ)
    (hb : BoundedBallChainsIntersect v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ) :
    IsRightCoherent (Series (integer v) X) := by
  intro a b A
  let AK := A.map (map (Subtype.val : integer v → K))
  obtain ⟨r, P, hAP, hgen, hind⟩ := exists_kernel_basis AK
  obtain ⟨U, G, hUG, hspan⟩ := exists_integral_span hinf hb hsurj P
    (fun _ hu => eq_zero_of_mulVec_eq_zero P hind hu)
  refine ⟨r, U, ?_, fun y hy => hspan y fun t => hgen _ ?_⟩
  · apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, hUG, ← Matrix.mul_assoc, hAP, Matrix.zero_mul]
    exact (Matrix.map_zero _ (by ext w; rfl)).symm
  · have h1 : AK * y.map (map (Subtype.val : integer v → K)) = 0 := by
      rw [← matrix_map_val_mul, hy]
      exact Matrix.map_zero _ (by ext w; rfl)
    funext i
    have := congrFun (congrFun h1 i) t
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

end Series

theorem realValueGroupLift : RealValueGroupLift.{u, w} := by
  intro K _ Γ v hsurj hΓ hb X _
  subst Γ
  let _ := denselyOrdered_top_real
  exact ⟨Series.hasFreeRightKernels_of_isRightCoherent
    (Series.isRightCoherent_of_bounded hasInfima_real hb hsurj),
    Series.innerRanksPreserved_of_bounded hasInfima_real hb hsurj⟩

theorem realCriterion : Statements.RealCriterion.{u, w} :=
  realCriterion_of realValueGroupLift

end B0176
