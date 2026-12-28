module

public import B0176.Valuation.BoundedFactorization
public import B0176.Valuation.RankOne

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w}

namespace Series

def IntegralFactorization (v : AddValuation K (WithTop Γ)) (X : Type w) : Prop :=
  ∀ ⦃m r n : ℕ⦄ (P : Mat (Series K X) m r), (∀ u, P *ᵥ u = 0 → u = 0) →
    ∀ h : Fin n → Fin r → Series K X, (∀ k, h k ∈ integralPreimage v P) →
    ∃ (G : Mat (Series K X) r r) (D : Fin n → Fin r → Series K X),
      (∀ j, (fun i => G i j) ∈ integralPreimage v P) ∧ (∀ k, h k = G *ᵥ D k) ∧
      (∀ k j, IsIntegral v (D k j)) ∧
      ∀ g : Fin r → Series K X, G *ᵥ g = 0 → (∀ j, (∀ k, D k j = 0) → g j = 0) → g = 0

theorem integralFactorization_of_bounded (hb : BoundedBallChainsIntersect v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : InterpolationOver Γ (ℕ ⊕ X)) :
    IntegralFactorization v X :=
  fun ⦃_ _ _⦄ P hP => exists_factorization_of_bounded P hb hsurj hP hI

theorem IntegralFactorization.innerRanks (hfac : IntegralFactorization v X) :
    InnerRanksPreserved v X := by
  intro a b A
  refine le_antisymm ?_ (innerRank_map_le (mapRingHom (integer v).subtype) A)
  set AK := A.map (map (Subtype.val : integer v → K))
  obtain ⟨U, W, hUW, hinj⟩ := exists_eq_mul_injective AK
  let h : Fin b → Fin (innerRank AK) → Series K X := fun t j => W j t
  have hcol : ∀ t, U *ᵥ h t = fun i => AK i t := by
    intro t
    funext i
    rw [congrFun (congrFun hUW i) t]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, h]
  have hh : ∀ t, h t ∈ integralPreimage v U := by
    intro t i
    rw [hcol t]
    exact isIntegral_map (A i t)
  obtain ⟨G, D, hG, hGD, hD, -⟩ := hfac U hinj h hh
  let Dm : Mat (Series K X) (innerRank AK) b := Matrix.of fun j t => D t j
  have hfac : AK = U * G * Dm := by
    refine Matrix.ext fun i t => ?_
    have h1 := congrFun (hcol t) i
    rw [hGD t] at h1
    rw [← h1, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Dm]
  have hDm : ∀ j t, IsIntegral v (Dm j t) := fun j t => by exact hD t j
  have hA : A = liftMatrix (U * G) (mul_isIntegral hG) * liftMatrix Dm hDm := by
    apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, map_liftMatrix, map_liftMatrix]
    exact hfac
  exact innerRank_le_of_eq_mul _ _ hA

theorem IntegralFactorization.sylvester (hfac : IntegralFactorization v X) :
    IsSylvesterDomain (Series (integer v) X) := by
  refine ⟨⟨0, 1, fun h0 => ?_⟩, fun {a b c} P Q hPQ => ?_⟩
  · have h1 := congrArg (fun f : Series (integer v) X => f.coeff []) h0
    simp [coeff_one] at h1
  · have h2 := (isSylvesterDomain (K := K) (X := X)).2
      (P.map (map (Subtype.val : integer v → K))) (Q.map (map (Subtype.val : integer v → K)))
      (by rw [← matrix_map_val_mul, hPQ]; exact Matrix.map_zero _ (by ext w; rfl))
    rwa [← hfac.innerRanks, ← hfac.innerRanks] at h2

theorem IntegralFactorization.weakDimension (hfac : IntegralFactorization v X) :
    WeakDimensionLETwo (Series (integer v) X) := by
  intro a b A m n Z R hAZ hZR
  set AK := A.map (map (Subtype.val : integer v → K))
  set ZK := Z.map (map (Subtype.val : integer v → K))
  set RK := R.map (map (Subtype.val : integer v → K))
  have hAZK : AK * ZK = 0 := by
    rw [← matrix_map_val_mul, hAZ]
    exact Matrix.map_zero _ (by ext w; rfl)
  have hZRK : ZK * RK = 0 := by
    rw [← matrix_map_val_mul, hZR]
    exact Matrix.map_zero _ (by ext w; rfl)
  obtain ⟨l, Uk, hAU, hgen, hind⟩ := exists_kernel_basis AK
  have hinj : ∀ u, Uk *ᵥ u = 0 → u = 0 := fun u hu => Series.eq_zero_of_mulVec_eq_zero Uk hind hu
  have hroot : ∀ t : Fin m, ∃ f, (fun i => ZK i t) = Uk *ᵥ f := by
    intro t
    refine hgen _ ?_
    funext i
    have := congrFun (congrFun hAZK i) t
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  choose f hf using hroot
  have hfN : ∀ t, f t ∈ integralPreimage v Uk := by
    intro t i
    rw [← hf t]
    exact isIntegral_map (Z i t)
  obtain ⟨G, D, hG, hGD, hD, hGinj⟩ := hfac Uk hinj f hfN
  let Dm : Mat (Series K X) l m := Matrix.of fun j t => D t j
  have hZfac : ZK = Uk * G * Dm := by
    refine Matrix.ext fun i t => ?_
    have h1 := congrFun (hf t) i
    rw [hGD t] at h1
    rw [h1, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Dm]
  have hDR : Dm * RK = 0 := by
    refine Matrix.ext fun j c => ?_
    let g : Fin l → Series K X := fun j => (Dm * RK) j c
    have hg : G *ᵥ g = 0 := by
      apply hinj
      funext i
      have h1 : (Uk * G * Dm * RK) i c = 0 := by
        rw [← hZfac, hZRK, Matrix.zero_apply]
      rw [Matrix.mul_assoc] at h1
      rw [Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, g] using h1
    have hgz := hGinj g hg (fun j hj => by
      simp [g, Matrix.mul_apply, Dm, hj])
    exact congrFun hgz j
  have hDm : ∀ j t, IsIntegral v (Dm j t) := fun j t => by exact hD t j
  refine ⟨l, liftMatrix (Uk * G) (mul_isIntegral hG), liftMatrix Dm hDm, ?_, ?_, ?_⟩
  · apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, map_liftMatrix, ← Matrix.mul_assoc, hAU, Matrix.zero_mul]
    exact (Matrix.map_zero _ (by ext w; rfl)).symm
  · apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, map_liftMatrix, map_liftMatrix]
    exact hZfac
  · apply matrix_map_val_injective
    simp only
    rw [matrix_map_val_mul, map_liftMatrix, hDR]
    exact (Matrix.map_zero _ (by ext w; rfl)).symm

theorem hasWeakGlobalDimension_two [Nonempty X] [Nontrivial Γ]
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hW : WeakDimensionLETwo (Series (integer v) X)) :
    HasWeakGlobalDimension (Series (integer v) X) 2 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t, ht, htop⟩ := exists_val_pos hsurj
  have htV : t ∈ integer v := ht.le
  have ht0 : (⟨t, htV⟩ : integer v) ≠ 0 := fun h =>
    (v.ne_top_iff).mp htop (congrArg Subtype.val h)
  have htu : ¬ IsUnit (⟨t, htV⟩ : integer v) := by
    rintro ⟨u, hu⟩
    have h1 : (u : integer v) * ↑u⁻¹ = 1 := u.mul_inv
    have h2 := congrArg (fun y : integer v => v (y : K)) h1
    simp only [Subring.coe_mul, Subring.coe_one, v.map_mul, v.map_one] at h2
    have h3 : v ((u : integer v) : K) = v t := by rw [hu]
    have h4 : 0 ≤ v ((↑u⁻¹ : integer v) : K) := (↑u⁻¹ : integer v).2
    have h5 : 0 < v ((u : integer v) : K) + v ((↑u⁻¹ : integer v) : K) := by
      rw [h3]
      exact lt_of_lt_of_le ht (le_add_of_nonneg_right h4)
    rw [h2] at h5
    exact lt_irrefl _ h5
  exact Or.inr (Or.inr ⟨rfl, hW,
    not_weakDimensionLEOne x ht0 htu⟩)

end Series

theorem finitelyGeneratedInterpolation_of_weakDimension [Nonempty X]
    (hW : WeakDimensionLETwo (Series (integer v) X)) (r : ℕ) :
    FinitelyGeneratedInterpolation v r := by
  by_contra h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨C, A, -, hX⟩ := exists_smallWitness h
  exact (hX X x).2.1 (hW _)

theorem properties_of_factorization [Nonempty X] [Nontrivial Γ]
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {P : Prop}
    (hsuff : P → Series.IntegralFactorization v X)
    (hnec : ¬ P → ¬ WeakDimensionLETwo (Series (integer v) X) ∧
      ¬ IsSylvesterDomain (Series (integer v) X) ∧ ¬ InnerRanksPreserved v X) :
    ValuationRingProperties v X P := by
  refine ⟨⟨fun h => ?_, fun h => Series.hasWeakGlobalDimension_two hsurj
    (hsuff h).weakDimension⟩, ⟨fun h => ?_, fun h => (hsuff h).sylvester⟩,
    ⟨fun h => ?_, fun h => (hsuff h).innerRanks⟩, fun h => (hnec h).1⟩
  · by_contra hp
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · norm_num at h
    · norm_num at h
    · exact (hnec hp).1 h
  · by_contra hp
    exact (hnec hp).2.1 h
  · by_contra hp
    exact (hnec hp).2.2 h

end B0176
