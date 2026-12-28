module

public import B0176.Rank.InnerRank
public import B0176.Series.FieldKernel
public import B0176.Series.Kernel
public import B0176.Series.Map
public import B0176.Valuation.IntegralFactorization
public import Mathlib.Logic.Equiv.List

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

variable (Γ) in
def AlphabetInterpolation (X : Type w) : Prop :=
  ∀ m n : ℕ, InterpolationBetween Γ (Finset (List X × Fin m)) (Option (Fin n × List X))

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
theorem InterpolationOver.alphabetInterpolation (h : InterpolationOver Γ ℕ) (X : Type w)
    [Countable X] : AlphabetInterpolation Γ X := by
  intro m n
  obtain ⟨sA, hA⟩ := exists_surjective_nat (Finset (List X × Fin m))
  obtain ⟨sB, hB⟩ := exists_surjective_nat (Option (Fin n × List X))
  exact h.interpolationBetween sA hA sB hB

theorem exists_val_neg [Nontrivial Γ] (hsurj : ∀ γ : Γ, ∃ x, v x = γ) : ∃ t : K, v t < 0 := by
  obtain ⟨γ, hγ⟩ := exists_ne (0 : Γ)
  rcases lt_or_gt_of_ne hγ with h | h
  · obtain ⟨t, ht⟩ := hsurj γ
    exact ⟨t, by rw [ht]; exact_mod_cast h⟩
  · obtain ⟨t, ht⟩ := hsurj (-γ)
    exact ⟨t, by rw [ht]; exact_mod_cast neg_neg_of_pos h⟩

theorem exists_val_pos [Nontrivial Γ] (hsurj : ∀ γ : Γ, ∃ x, v x = γ) :
    ∃ t : K, 0 < v t ∧ v t ≠ ⊤ := by
  obtain ⟨γ, hγ⟩ := exists_ne (0 : Γ)
  rcases lt_or_gt_of_ne hγ with h | h
  · obtain ⟨t, ht⟩ := hsurj (-γ)
    exact ⟨t, by rw [ht]; exact_mod_cast neg_pos_of_neg h, by rw [ht]; exact WithTop.coe_ne_top⟩
  · obtain ⟨t, ht⟩ := hsurj γ
    exact ⟨t, by rw [ht]; exact_mod_cast h, by rw [ht]; exact WithTop.coe_ne_top⟩

namespace Series

variable {X : Type w}

def liftIntegral (f : Series K X) (hf : IsIntegral v f) : Series (integer v) X :=
  ⟨fun w => ⟨f.coeff w, hf w⟩⟩

theorem map_liftIntegral (f : Series K X) (hf : IsIntegral v f) :
    map (Subtype.val : integer v → K) (liftIntegral f hf) = f := by
  ext w
  rfl

theorem isIntegral_map (f : Series (integer v) X) :
    IsIntegral v (map (Subtype.val : integer v → K) f) := fun w => (f.coeff w).2

theorem map_val_injective :
    Function.Injective (map (Subtype.val : integer v → K) : Series (integer v) X → Series K X) := by
  intro f g h
  ext w
  exact congrArg (fun s : Series K X => s.coeff w) h

theorem matrix_map_val_injective {a b : ℕ} :
    Function.Injective fun A : Mat (Series (integer v) X) a b =>
      A.map (map (Subtype.val : integer v → K)) :=
  Matrix.map_injective map_val_injective

theorem matrix_map_val_mul {a b c : ℕ} (A : Mat (Series (integer v) X) a b)
    (B : Mat (Series (integer v) X) b c) :
    (A * B).map (map (Subtype.val : integer v → K)) =
      A.map (map (Subtype.val : integer v → K)) * B.map (map (Subtype.val : integer v → K)) :=
  Matrix.map_mul (f := mapRingHom (integer v).subtype)

def liftMatrix {a b : ℕ} (M : Mat (Series K X) a b) (hM : ∀ i j, IsIntegral v (M i j)) :
    Mat (Series (integer v) X) a b :=
  Matrix.of fun i j => liftIntegral (M i j) (hM i j)

theorem map_liftMatrix {a b : ℕ} (M : Mat (Series K X) a b) (hM : ∀ i j, IsIntegral v (M i j)) :
    (liftMatrix M hM).map (map (Subtype.val : integer v → K)) = M :=
  Matrix.ext fun i j => map_liftIntegral (M i j) (hM i j)

theorem mul_isIntegral {a r : ℕ} {U : Mat (Series K X) a r} {G : Mat (Series K X) r r}
    (hG : ∀ j, (fun i => G i j) ∈ integralPreimage v U) : ∀ i j, IsIntegral v ((U * G) i j) := by
  intro i j
  have h := hG j i
  have e : (U *ᵥ fun i => G i j) i = (U * G) i j := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rwa [e] at h

variable [Nontrivial Γ]

theorem innerRank_le_innerRank_map_integer (hsph : IsSphericallyComplete v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : AlphabetInterpolation Γ X) {a b : ℕ}
    (A : Mat (Series (integer v) X) a b) :
    innerRank A ≤ innerRank (A.map (map (Subtype.val : integer v → K))) := by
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
  obtain ⟨G, D, hG, hGD, hD, -⟩ := exists_integral_factorization U hsph hsurj
    (exists_val_neg hsurj) hinj (hI a b) h hh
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

theorem innerRanksPreserved (hsph : IsSphericallyComplete v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hI : AlphabetInterpolation Γ X) : InnerRanksPreserved v X := by
  intro a b A
  refine le_antisymm (innerRank_le_innerRank_map_integer hsph hsurj hI A) ?_
  exact innerRank_map_le (mapRingHom (integer v).subtype) A

theorem isSylvesterDomain_integer (hsph : IsSphericallyComplete v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : AlphabetInterpolation Γ X) :
    IsSylvesterDomain (Series (integer v) X) := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun {a b c} P Q hPQ => ?_⟩
  · have h1 := congrArg (fun f : Series (integer v) X => f.coeff []) h
    simp [coeff_one] at h1
  · have h := (isSylvesterDomain (K := K) (X := X)).2
      (P.map (map (Subtype.val : integer v → K))) (Q.map (map (Subtype.val : integer v → K)))
      (by rw [← matrix_map_val_mul, hPQ]; exact Matrix.map_zero _ (by ext w; rfl))
    rwa [← innerRanksPreserved hsph hsurj hI, ← innerRanksPreserved hsph hsurj hI] at h

theorem weakDimensionLETwo_integer (hsph : IsSphericallyComplete v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : AlphabetInterpolation Γ X) :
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
  obtain ⟨G, D, hG, hGD, hD, hGinj⟩ := exists_integral_factorization Uk hsph hsurj
    (exists_val_neg hsurj) hinj (hI b m) f hfN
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

theorem hasWeakGlobalDimension_integer (hsph : IsSphericallyComplete v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : AlphabetInterpolation Γ X) [Nonempty X] :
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
  exact Or.inr (Or.inr ⟨rfl, weakDimensionLETwo_integer hsph hsurj hI,
    not_weakDimensionLEOne x ht0 htu⟩)

end Series

end B0176
