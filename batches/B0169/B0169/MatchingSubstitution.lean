module

public import B0169.PairSubstitution

@[expose] public section

namespace B0169

open Module Finset

def matchingOfPairs : Fin 10 → Fin 10 → Fin 15 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 3, 6], ![0, 0, 0, 0, 0, 1, 4, 0, 0, 9],
    ![0, 0, 0, 0, 2, 0, 7, 0, 10, 0], ![0, 0, 0, 0, 5, 8, 0, 11, 0, 0],
    ![0, 0, 2, 5, 0, 0, 0, 0, 0, 12], ![0, 1, 0, 8, 0, 0, 0, 0, 13, 0],
    ![0, 4, 7, 0, 0, 0, 0, 14, 0, 0], ![0, 0, 0, 11, 0, 0, 14, 0, 0, 0],
    ![3, 0, 10, 0, 0, 13, 0, 0, 0, 0], ![6, 9, 0, 0, 12, 0, 0, 0, 0, 0]]

theorem matchingOfPairs_spec : ∀ j₁ j₂ : Fin 10, pairFirst j₁ ≠ pairFirst j₂ →
    pairFirst j₁ ≠ pairSecond j₂ → pairSecond j₁ ≠ pairFirst j₂ → pairSecond j₁ ≠ pairSecond j₂ →
    (matchingFirst (matchingOfPairs j₁ j₂) = j₁ ∧ matchingSecond (matchingOfPairs j₁ j₂) = j₂) ∨
      (matchingFirst (matchingOfPairs j₁ j₂) = j₂ ∧
        matchingSecond (matchingOfPairs j₁ j₂) = j₁) := by
  decide

theorem matching_pairs_disjoint : ∀ x : Fin 15,
    pairFirst (matchingFirst x) ≠ pairFirst (matchingSecond x) ∧
      pairFirst (matchingFirst x) ≠ pairSecond (matchingSecond x) ∧
      pairSecond (matchingFirst x) ≠ pairFirst (matchingSecond x) ∧
      pairSecond (matchingFirst x) ≠ pairSecond (matchingSecond x) := by
  decide

theorem matchingPoint_ne : ∀ x : Fin 15,
    matchingPoint x ≠ pairFirst (matchingFirst x) ∧ matchingPoint x ≠ pairSecond (matchingFirst x) ∧
      matchingPoint x ≠ pairFirst (matchingSecond x) ∧
      matchingPoint x ≠ pairSecond (matchingSecond x) := by
  decide

theorem eq_matchingPoint : ∀ (x : Fin 15) (z : Fin 5), z ≠ pairFirst (matchingFirst x) →
    z ≠ pairSecond (matchingFirst x) → z ≠ pairFirst (matchingSecond x) →
    z ≠ pairSecond (matchingSecond x) → z = matchingPoint x := by
  decide

theorem eq_of_matching_eq : ∀ x x' : Fin 15,
    (matchingFirst x = matchingFirst x' ∧ matchingSecond x = matchingSecond x') ∨
      (matchingFirst x = matchingSecond x' ∧ matchingSecond x = matchingFirst x') → x = x' := by
  decide

theorem apply_ne_pairMap (σ : Equiv.Perm (Fin 5)) (j : Fin 10) {z : Fin 5}
    (h₁ : z ≠ pairFirst j) (h₂ : z ≠ pairSecond j) :
    σ z ≠ pairFirst (pairMap σ j) ∧ σ z ≠ pairSecond (pairMap σ j) := by
  rcases pairMap_spec σ j with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
  · exact ⟨σ.injective.ne h₁, σ.injective.ne h₂⟩
  · exact ⟨σ.injective.ne h₂, σ.injective.ne h₁⟩

theorem pairMap_disjoint (σ : Equiv.Perm (Fin 5)) {j₁ j₂ : Fin 10}
    (d₁ : pairFirst j₁ ≠ pairFirst j₂) (d₂ : pairFirst j₁ ≠ pairSecond j₂)
    (d₃ : pairSecond j₁ ≠ pairFirst j₂) (d₄ : pairSecond j₁ ≠ pairSecond j₂) :
    pairFirst (pairMap σ j₁) ≠ pairFirst (pairMap σ j₂) ∧
      pairFirst (pairMap σ j₁) ≠ pairSecond (pairMap σ j₂) ∧
      pairSecond (pairMap σ j₁) ≠ pairFirst (pairMap σ j₂) ∧
      pairSecond (pairMap σ j₁) ≠ pairSecond (pairMap σ j₂) := by
  obtain ⟨a₁, a₂⟩ := apply_ne_pairMap σ j₂ d₁ d₂
  obtain ⟨b₁, b₂⟩ := apply_ne_pairMap σ j₂ d₃ d₄
  rcases pairMap_spec σ j₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
  · exact ⟨a₁, a₂, b₁, b₂⟩
  · exact ⟨b₁, b₂, a₁, a₂⟩

def matchingMap (σ : Equiv.Perm (Fin 5)) (x : Fin 15) : Fin 15 :=
  matchingOfPairs (pairMap σ (matchingFirst x)) (pairMap σ (matchingSecond x))

theorem matchingMap_spec (σ : Equiv.Perm (Fin 5)) (x : Fin 15) :
    (matchingFirst (matchingMap σ x) = pairMap σ (matchingFirst x) ∧
        matchingSecond (matchingMap σ x) = pairMap σ (matchingSecond x)) ∨
      (matchingFirst (matchingMap σ x) = pairMap σ (matchingSecond x) ∧
        matchingSecond (matchingMap σ x) = pairMap σ (matchingFirst x)) := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := matching_pairs_disjoint x
  obtain ⟨e₁, e₂, e₃, e₄⟩ := pairMap_disjoint σ d₁ d₂ d₃ d₄
  exact matchingOfPairs_spec _ _ e₁ e₂ e₃ e₄

theorem matchingPoint_matchingMap (σ : Equiv.Perm (Fin 5)) (x : Fin 15) :
    matchingPoint (matchingMap σ x) = σ (matchingPoint x) := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := matchingPoint_ne x
  obtain ⟨a₁, a₂⟩ := apply_ne_pairMap σ (matchingFirst x) p₁ p₂
  obtain ⟨b₁, b₂⟩ := apply_ne_pairMap σ (matchingSecond x) p₃ p₄
  rcases matchingMap_spec σ x with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact (eq_matchingPoint _ _ (by rw [e₁]; exact a₁) (by rw [e₁]; exact a₂)
      (by rw [e₂]; exact b₁) (by rw [e₂]; exact b₂)).symm
  · exact (eq_matchingPoint _ _ (by rw [e₁]; exact b₁) (by rw [e₁]; exact b₂)
      (by rw [e₂]; exact a₁) (by rw [e₂]; exact a₂)).symm

theorem matchingMap_injective (σ : Equiv.Perm (Fin 5)) : Function.Injective (matchingMap σ) := by
  intro x x' h
  apply eq_of_matching_eq
  have hi := pairMap_injective σ
  rcases matchingMap_spec σ x with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    rcases matchingMap_spec σ x' with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩ <;> rw [h] at e₁ e₂
  · exact Or.inl ⟨hi (e₁.symm.trans f₁), hi (e₂.symm.trans f₂)⟩
  · exact Or.inr ⟨hi (e₁.symm.trans f₁), hi (e₂.symm.trans f₂)⟩
  · exact Or.inr ⟨hi (e₂.symm.trans f₂), hi (e₁.symm.trans f₁)⟩
  · exact Or.inl ⟨hi (e₂.symm.trans f₂), hi (e₁.symm.trans f₁)⟩

noncomputable def matchingPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 15) :=
  Equiv.ofBijective (matchingMap σ)
    (Finite.injective_iff_bijective.1 (matchingMap_injective σ))

theorem matchingPerm_apply (σ : Equiv.Perm (Fin 5)) (x : Fin 15) :
    matchingPerm σ x = matchingMap σ x := rfl

def MatchingSwapped (σ : Equiv.Perm (Fin 5)) (x : Fin 15) : Prop :=
  matchingFirst (matchingMap σ x) ≠ pairMap σ (matchingFirst x)

instance (σ : Equiv.Perm (Fin 5)) (x : Fin 15) : Decidable (MatchingSwapped σ x) :=
  inferInstanceAs (Decidable (_ ≠ _))

theorem matchingMap_of_not_swapped {σ : Equiv.Perm (Fin 5)} {x : Fin 15}
    (hs : ¬MatchingSwapped σ x) :
    matchingFirst (matchingMap σ x) = pairPerm σ (matchingFirst x) ∧
      matchingSecond (matchingMap σ x) = pairPerm σ (matchingSecond x) := by
  have e : matchingFirst (matchingMap σ x) = pairMap σ (matchingFirst x) := not_not.1 hs
  rcases matchingMap_spec σ x with ⟨_, e₂⟩ | ⟨e₁, _⟩
  · exact ⟨e, e₂⟩
  · exact absurd (pairMap_injective σ (e.symm.trans e₁)) fun h =>
      (matching_pairs_disjoint x).1 (by rw [h])

theorem matchingMap_of_swapped {σ : Equiv.Perm (Fin 5)} {x : Fin 15}
    (hs : MatchingSwapped σ x) :
    matchingFirst (matchingMap σ x) = pairPerm σ (matchingSecond x) ∧
      matchingSecond (matchingMap σ x) = pairPerm σ (matchingFirst x) := by
  rcases matchingMap_spec σ x with ⟨e₁, _⟩ | ⟨e₁, e₂⟩
  · exact absurd e₁ hs
  · exact ⟨e₁, e₂⟩

theorem sum_four_comm {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : Fin n → Fin n → Fin n → Fin n → R) :
    ∑ a, ∑ c, ∑ a', ∑ c', f a c a' c' = ∑ a', ∑ c', ∑ a, ∑ c, f a c a' c' :=
  calc ∑ a, ∑ c, ∑ a', ∑ c', f a c a' c' = ∑ a, ∑ a', ∑ c, ∑ c', f a c a' c' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ c, ∑ c', f a c a' c' := Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ c', ∑ c, f a c a' c' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a', ∑ c', ∑ a, ∑ c, f a c a' c' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_bilinear_reindex {R : Type*} [CommRing R] {n : ℕ} (M₁ M₂ : Fin n → Fin n → R)
    (B₁ B₂ : Fin n → R) (Y : Fin n → Fin n → R) :
    ∑ a, ∑ c, (∑ a', M₁ a a' * B₁ a') * (∑ c', M₂ c c' * B₂ c') * Y a c =
      ∑ a', ∑ c', B₁ a' * B₂ c' * ∑ a, ∑ c, M₁ a a' * M₂ c c' * Y a c := by
  have e : ∀ a c, (∑ a', M₁ a a' * B₁ a') * (∑ c', M₂ c c' * B₂ c') * Y a c =
      ∑ a', ∑ c', B₁ a' * B₂ c' * (M₁ a a' * M₂ c c' * Y a c) := fun a c => by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => e a c]
  simp only [Finset.mul_sum]
  exact sum_four_comm fun a c a' c' => B₁ a' * B₂ c' * (M₁ a a' * M₂ c c' * Y a c)

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

noncomputable def matchingSubstitute (τ : Fin b → Fin b → F) (σ : Equiv.Perm (Fin 5))
    (y : Fin 15 → Fin b → Fin b → Dual F W) : Fin 15 → Fin b → Fin b → Dual F W :=
  fun x' a' c' => if MatchingSwapped σ ((matchingPerm σ).symm x') then
      ∑ a, ∑ c, (substitutionCoeff τ σ (matchingFirst ((matchingPerm σ).symm x')) a c' *
        substitutionCoeff τ σ (matchingSecond ((matchingPerm σ).symm x')) c a') •
          y ((matchingPerm σ).symm x') a c
    else ∑ a, ∑ c, (substitutionCoeff τ σ (matchingFirst ((matchingPerm σ).symm x')) a a' *
        substitutionCoeff τ σ (matchingSecond ((matchingPerm σ).symm x')) c c') •
          y ((matchingPerm σ).symm x') a c

theorem matchingExpansion_comp_perm (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (τ : Fin b → Fin b → F) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) (σ : Equiv.Perm (Fin 5))
    (y : Fin 15 → Fin b → Fin b → Dual F W) (h : Fin 5 → W) :
    matchingExpansion β y (h ∘ σ) = matchingExpansion β (matchingSubstitute τ σ y) h := by
  have key : ∀ x, ∑ a, ∑ c,
      β a ((h ∘ σ) (pairFirst (matchingFirst x))) ((h ∘ σ) (pairSecond (matchingFirst x))) *
        β c ((h ∘ σ) (pairFirst (matchingSecond x))) ((h ∘ σ) (pairSecond (matchingSecond x))) *
          y x a c ((h ∘ σ) (matchingPoint x)) = ∑ a', ∑ c',
      β a' (h (pairFirst (matchingFirst (matchingPerm σ x))))
        (h (pairSecond (matchingFirst (matchingPerm σ x)))) *
      β c' (h (pairFirst (matchingSecond (matchingPerm σ x))))
        (h (pairSecond (matchingSecond (matchingPerm σ x)))) *
      matchingSubstitute τ σ y (matchingPerm σ x) a' c' (h (matchingPoint (matchingPerm σ x))) := by
    intro x
    simp only [Function.comp_apply, apply_comp_perm_eq_sum β τ hτ, matchingSubstitute,
      Equiv.symm_apply_apply]
    rw [matchingPerm_apply, matchingPoint_matchingMap]
    by_cases hs : MatchingSwapped σ x
    · obtain ⟨e₁, e₂⟩ := matchingMap_of_swapped hs
      simp only [ite_eq_left hs]
      rw [e₁, e₂, sum_bilinear_reindex, Finset.sum_comm]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · obtain ⟨e₁, e₂⟩ := matchingMap_of_not_swapped hs
      simp only [ite_eq_right hs]
      rw [e₁, e₂, sum_bilinear_reindex]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  unfold matchingExpansion
  rw [Finset.sum_congr rfl fun x _ => key x]
  exact Equiv.sum_comp (matchingPerm σ) (fun x' => ∑ a', ∑ c',
    β a' (h (pairFirst (matchingFirst x'))) (h (pairSecond (matchingFirst x'))) *
      β c' (h (pairFirst (matchingSecond x'))) (h (pairSecond (matchingSecond x'))) *
        matchingSubstitute τ σ y x' a' c' (h (matchingPoint x')))

theorem matchingExpansion_sub (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (y y' : Fin 15 → Fin b → Fin b → Dual F W) (h : Fin 5 → W) :
    matchingExpansion β (y - y') h = matchingExpansion β y h - matchingExpansion β y' h := by
  simp only [matchingExpansion, Pi.sub_apply, LinearMap.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

theorem eq_of_matchingExpansion_eq {β : Fin b → W →ₗ[F] W →ₗ[F] F}
    (hfree : FreeCoordinates β) {y y' : Fin 15 → Fin b → Fin b → Dual F W}
    (hy : ∀ h, matchingExpansion β y h = matchingExpansion β y' h) : y = y' :=
  sub_eq_zero.1 (hfree.2 (y - y') fun h => by rw [matchingExpansion_sub, hy h, sub_self])

end B0169
