module

public import B0169.FreeCoordinates

@[expose] public section

namespace B0169

open Module Finset

def pairIndex : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

def complementPosition : Fin 10 → Fin 5 → Fin 3 :=
  ![![0, 0, 0, 1, 2], ![0, 0, 0, 1, 2], ![0, 0, 1, 0, 2], ![0, 0, 1, 2, 0], ![0, 0, 0, 1, 2],
    ![0, 0, 1, 0, 2], ![0, 0, 1, 2, 0], ![0, 1, 0, 0, 2], ![0, 1, 0, 2, 0], ![0, 1, 2, 0, 0]]

theorem pairIndex_spec : ∀ a b : Fin 5, a ≠ b →
    (pairFirst (pairIndex a b) = a ∧ pairSecond (pairIndex a b) = b) ∨
      (pairFirst (pairIndex a b) = b ∧ pairSecond (pairIndex a b) = a) := by
  decide

theorem eq_of_pair_eq : ∀ j j' : Fin 10,
    (pairFirst j = pairFirst j' ∧ pairSecond j = pairSecond j') ∨
      (pairFirst j = pairSecond j' ∧ pairSecond j = pairFirst j') → j = j' := by
  decide

theorem pairComplement_complementPosition : ∀ (j : Fin 10) (x : Fin 5), x ≠ pairFirst j →
    x ≠ pairSecond j → pairComplement j (complementPosition j x) = x := by
  decide

theorem pairFirst_ne_pairSecond : ∀ j, pairFirst j ≠ pairSecond j := by
  decide

def pairMap (σ : Equiv.Perm (Fin 5)) (j : Fin 10) : Fin 10 :=
  pairIndex (σ (pairFirst j)) (σ (pairSecond j))

theorem pairMap_spec (σ : Equiv.Perm (Fin 5)) (j : Fin 10) :
    (pairFirst (pairMap σ j) = σ (pairFirst j) ∧ pairSecond (pairMap σ j) = σ (pairSecond j)) ∨
      (pairFirst (pairMap σ j) = σ (pairSecond j) ∧
        pairSecond (pairMap σ j) = σ (pairFirst j)) :=
  pairIndex_spec _ _ (σ.injective.ne (pairFirst_ne_pairSecond j))

theorem pairMap_injective (σ : Equiv.Perm (Fin 5)) : Function.Injective (pairMap σ) := by
  intro j j' h
  apply eq_of_pair_eq
  rcases pairMap_spec σ j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases pairMap_spec σ j' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h] at h1 h2
  · exact Or.inl ⟨σ.injective (h1.symm.trans h3), σ.injective (h2.symm.trans h4)⟩
  · exact Or.inr ⟨σ.injective (h1.symm.trans h3), σ.injective (h2.symm.trans h4)⟩
  · exact Or.inr ⟨σ.injective (h2.symm.trans h4), σ.injective (h1.symm.trans h3)⟩
  · exact Or.inl ⟨σ.injective (h2.symm.trans h4), σ.injective (h1.symm.trans h3)⟩

noncomputable def pairPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 10) :=
  Equiv.ofBijective (pairMap σ) (Finite.injective_iff_bijective.1 (pairMap_injective σ))

theorem pairPerm_apply (σ : Equiv.Perm (Fin 5)) (j : Fin 10) : pairPerm σ j = pairMap σ j := rfl

def complementMap (σ : Equiv.Perm (Fin 5)) (j : Fin 10) (c : Fin 3) : Fin 3 :=
  complementPosition (pairMap σ j) (σ (pairComplement j c))

theorem pairComplement_complementMap (σ : Equiv.Perm (Fin 5)) (j : Fin 10) (c : Fin 3) :
    pairComplement (pairMap σ j) (complementMap σ j c) = σ (pairComplement j c) := by
  have hne := pairComplement_ne j c
  rcases pairMap_spec σ j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pairComplement_complementPosition _ _ (by rw [h1]; exact σ.injective.ne hne.1)
      (by rw [h2]; exact σ.injective.ne hne.2)
  · exact pairComplement_complementPosition _ _ (by rw [h1]; exact σ.injective.ne hne.2)
      (by rw [h2]; exact σ.injective.ne hne.1)

theorem complementMap_injective (σ : Equiv.Perm (Fin 5)) (j : Fin 10) :
    Function.Injective (complementMap σ j) := by
  intro c c' h
  have e := congrArg (pairComplement (pairMap σ j)) h
  rw [pairComplement_complementMap, pairComplement_complementMap] at e
  exact (pairComplement_strictMono j).injective (σ.injective e)

noncomputable def complementPerm (σ : Equiv.Perm (Fin 5)) (j : Fin 10) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (complementMap σ j)
    (Finite.injective_iff_bijective.1 (complementMap_injective σ j))

theorem comp_pairComplement (σ : Equiv.Perm (Fin 5)) (j : Fin 10) :
    ⇑σ ∘ pairComplement j = pairComplement (pairPerm σ j) ∘ complementPerm σ j :=
  funext fun c => (pairComplement_complementMap σ j c).symm

def PairFlipped (σ : Equiv.Perm (Fin 5)) (j : Fin 10) : Prop :=
  σ (pairFirst j) ≠ pairFirst (pairMap σ j)

instance (σ : Equiv.Perm (Fin 5)) (j : Fin 10) : Decidable (PairFlipped σ j) :=
  inferInstanceAs (Decidable (_ ≠ _))

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

theorem apply_comp_perm (γ : W →ₗ[F] W →ₗ[F] F) (σ : Equiv.Perm (Fin 5)) (j : Fin 10)
    (h : Fin 5 → W) :
    γ (h (σ (pairFirst j))) (h (σ (pairSecond j))) =
      if PairFlipped σ j then γ.flip (h (pairFirst (pairPerm σ j))) (h (pairSecond (pairPerm σ j)))
      else γ (h (pairFirst (pairPerm σ j))) (h (pairSecond (pairPerm σ j))) := by
  rw [pairPerm_apply]
  rcases pairMap_spec σ j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (show ¬PairFlipped σ j from not_not.2 h1.symm), h1, h2]
  · have hf : PairFlipped σ j := by
      change σ (pairFirst j) ≠ _
      rw [h1]
      exact σ.injective.ne (pairFirst_ne_pairSecond j)
    rw [ite_eq_left hf, h1, h2, LinearMap.flip_apply]

def substitutionCoeff {b : ℕ} (τ : Fin b → Fin b → F) (σ : Equiv.Perm (Fin 5)) (j : Fin 10)
    (i k : Fin b) : F :=
  if PairFlipped σ j then τ i k else if i = k then 1 else 0

theorem apply_comp_perm_eq_sum {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (τ : Fin b → Fin b → F) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) (σ : Equiv.Perm (Fin 5))
    (j : Fin 10) (i : Fin b) (h : Fin 5 → W) :
    β i (h (σ (pairFirst j))) (h (σ (pairSecond j))) = ∑ k, substitutionCoeff τ σ j i k *
      β k (h (pairFirst (pairPerm σ j))) (h (pairSecond (pairPerm σ j))) := by
  rw [apply_comp_perm]
  unfold substitutionCoeff
  by_cases hf : PairFlipped σ j
  · simp only [ite_eq_left hf, hτ i, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  · simp only [ite_eq_right hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]

noncomputable def pairSubstitute {b : ℕ} (τ : Fin b → Fin b → F) (σ : Equiv.Perm (Fin 5))
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F :=
  fun j' k => ∑ i, substitutionCoeff τ σ ((pairPerm σ).symm j') i k •
    permAction F W 3 (complementPerm σ ((pairPerm σ).symm j')) (G ((pairPerm σ).symm j') i)

theorem pairExpansion_comp_perm {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (τ : Fin b → Fin b → F) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) (σ : Equiv.Perm (Fin 5))
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (h : Fin 5 → W) :
    pairExpansion β G (h ∘ σ) = pairExpansion β (pairSubstitute τ σ G) h := by
  have key : ∀ j, ∑ i, β i ((h ∘ σ) (pairFirst j)) ((h ∘ σ) (pairSecond j)) *
      G j i ((h ∘ σ) ∘ pairComplement j) = ∑ k, β k (h (pairFirst (pairPerm σ j)))
        (h (pairSecond (pairPerm σ j))) * pairSubstitute τ σ G (pairPerm σ j) k
          (h ∘ pairComplement (pairPerm σ j)) := by
    intro j
    have hc : (h ∘ σ) ∘ pairComplement j = (h ∘ pairComplement (pairPerm σ j)) ∘
        complementPerm σ j := by
      rw [Function.comp_assoc, comp_pairComplement, ← Function.comp_assoc]
    simp only [Function.comp_apply, hc, apply_comp_perm_eq_sum β τ hτ, pairSubstitute,
      Equiv.symm_apply_apply, _root_.sum_apply, _root_.smul_apply,
      permAction_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  unfold pairExpansion
  rw [Finset.sum_congr rfl fun j _ => key j]
  exact Equiv.sum_comp (pairPerm σ) (fun j' => ∑ k, β k (h (pairFirst j')) (h (pairSecond j')) *
    pairSubstitute τ σ G j' k (h ∘ pairComplement j'))

theorem pairExpansion_sub {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (G G' : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (h : Fin 5 → W) :
    pairExpansion β (G - G') h = pairExpansion β G h - pairExpansion β G' h := by
  simp only [pairExpansion, Pi.sub_apply, _root_.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

theorem matchingExpansion_zero {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (h : Fin 5 → W) :
    matchingExpansion β 0 h = 0 := by
  simp [matchingExpansion]

theorem sub_mem_of_pairExpansion_eq {b : ℕ} {β : Fin b → W →ₗ[F] W →ₗ[F] F}
    (hfree : FreeCoordinates β) {G G' : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F}
    (hG : ∀ h, pairExpansion β G h = pairExpansion β G' h) (j : Fin 10) (i : Fin b) :
    G j i - G' j i ∈ LinearMap.range (pairSum β) :=
  hfree.1 (G - G') 0 (fun h => by rw [pairExpansion_sub, matchingExpansion_zero, hG h, sub_self])
    j i

end B0169
