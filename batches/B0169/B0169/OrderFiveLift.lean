module

public import B0169.MatchingExpansion
public import B0169.OrderFiveCoefficient
public import B0169.OrderFiveRemainder

@[expose] public section

namespace B0169

open Module Finset

theorem pairPerm_swap_two_three_zero : pairPerm (Equiv.swap 2 3) 0 = 0 := by
  rw [pairPerm_apply]
  decide

theorem not_pairFlipped_swap_two_three_zero : ¬PairFlipped (Equiv.swap 2 3) 0 := by
  decide

theorem complementPerm_swap_two_three_zero :
    complementPerm (Equiv.swap 2 3) 0 = Equiv.swap 0 1 :=
  Equiv.ext fun c => by
    change complementMap (Equiv.swap 2 3) 0 c = Equiv.swap 0 1 c
    revert c
    decide

theorem pairPerm_swap_two_three_seven : pairPerm (Equiv.swap 2 3) 7 = 7 := by
  rw [pairPerm_apply]
  decide

theorem pairFlipped_swap_two_three_seven : PairFlipped (Equiv.swap 2 3) 7 := by
  decide

theorem complementPerm_swap_two_three_seven : complementPerm (Equiv.swap 2 3) 7 = 1 :=
  Equiv.ext fun c => by
    change complementMap (Equiv.swap 2 3) 7 c = c
    revert c
    decide

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

theorem flip_coefficient_eq_of_symmetric {β : Fin b → W →ₗ[F] W →ₗ[F] F}
    (hβ : LinearIndependent F β) (τ : Fin b → Fin b → F)
    (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {i : Fin b} (hi : (β i).flip = β i) (k : Fin b) :
    τ i k = if k = i then 1 else 0 := by
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
  have e : τ i = Pi.single i 1 := hinj (by
    simp only [Fintype.linearCombination_apply]
    rw [← hτ i, hi]
    simp [Pi.single_apply])
  rw [e, Pi.single_apply]

variable [FiniteDimensional F W] {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {L : ℕ}
  {β : Fin b → W →ₗ[F] W →ₗ[F] F}

theorem exists_symmetric_lift_of_three_ne_zero (hB : HasSlopeGT B L) (hL : 2 ≤ L)
    (hflip : IsFlipStable B) (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent F β)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i) (hfree : FreeCoordinates β)
    (τ : Fin b → Fin b → F) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {s : ℕ}
    (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (hsym : ∀ a : Fin b → F, (∑ i, a i • β i).flip = ∑ i, a i • β i →
      ∃ a' : Fin b → F, (∀ j : Fin b, s ≤ j.val → a' j = 0) ∧
        ∑ i, a i • β i = ∑ i, a' i • β i)
    (h3 : (3 : F) ≠ 0) {G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F}
    (hG : ∀ (σ : Equiv.Perm (Fin 5)) h, pairExpansion β G (h ∘ σ) = pairExpansion β G h)
    (i : Fin b) (hi : i.val < s) :
    ∃ C : (Fin 3 → W) →ₘₗ[F] F,
      (∀ σ, permAction F W 3 σ C = C) ∧ G 0 i - C ∈ LinearMap.range (pairSum β) := by
  classical
  let Gt : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F := fun _ k => if k.val < s then G 0 k else 0
  have hGt : ∀ j k, G j k - Gt j k ∈ LinearMap.range (pairSum β) := by
    intro j k
    by_cases hk : k.val < s
    · simp only [Gt, hk, ite_true]
      exact coefficient_sub_mem hfree τ hτ hG j k
    · simp only [Gt, hk, ite_false, sub_zero]
      have h0 := coefficient_mem_of_le hfree τ hτ hG hsym hβ k (not_lt.1 hk)
      simpa using add_mem (coefficient_sub_mem hfree τ hτ hG j k) h0
  have hstab : ∀ (σ : Equiv.Perm (Fin 3)) m, m ∈ LinearMap.range (pairSum β) →
      permAction F W 3 σ m ∈ LinearMap.range (pairSum β) := by
    rintro σ _ ⟨u, rfl⟩
    exact permAction_pairSum_mem hflip hspan hβB σ u
  have hD : ∀ j k, pairSubstitute τ (Equiv.swap 2 3) Gt j k - Gt j k ∈
      LinearMap.range (pairSum β) := by
    intro j k
    have e1 : pairSubstitute τ (Equiv.swap 2 3) Gt j k -
        pairSubstitute τ (Equiv.swap 2 3) G j k ∈ LinearMap.range (pairSum β) := by
      simp only [pairSubstitute, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hd : Gt ((pairPerm (Equiv.swap 2 3)).symm j) i - G ((pairPerm (Equiv.swap 2 3)).symm j) i
          ∈ LinearMap.range (pairSum β) := by
        rw [← neg_sub]
        exact neg_mem (hGt _ _)
      have hm := Submodule.smul_mem (LinearMap.range (pairSum β))
        (substitutionCoeff τ (Equiv.swap 2 3) ((pairPerm (Equiv.swap 2 3)).symm j) i k)
        (hstab (complementPerm (Equiv.swap 2 3) ((pairPerm (Equiv.swap 2 3)).symm j)) _ hd)
      rw [map_sub, smul_sub] at hm
      exact hm
    have e2 := pairSubstitute_sub_mem hfree τ hτ hG (Equiv.swap 2 3) j k
    have e3 := hGt j k
    have e : pairSubstitute τ (Equiv.swap 2 3) Gt j k - Gt j k =
        (pairSubstitute τ (Equiv.swap 2 3) Gt j k - pairSubstitute τ (Equiv.swap 2 3) G j k) +
          (pairSubstitute τ (Equiv.swap 2 3) G j k - G j k) + (G j k - Gt j k) := by abel
    rw [e]
    exact add_mem (add_mem e1 e2) e3
  have hD7 : ∀ k, pairSubstitute τ (Equiv.swap 2 3) Gt 7 k = Gt 7 k := by
    intro k
    rw [pairSubstitute_of_pairFlipped τ pairPerm_swap_two_three_seven
      pairFlipped_swap_two_three_seven, complementPerm_swap_two_three_seven, map_one]
    have hterm : ∀ i', τ i' k • (1 : Module.End F ((Fin 3 → W) →ₘₗ[F] F)) (Gt 7 i') =
        if i' = k then Gt 7 k else 0 := by
      intro i'
      rw [one_apply_eq_self]
      by_cases hi' : i'.val < s
      · rw [flip_coefficient_eq_of_symmetric hβ τ hτ (hβs i' hi') k]
        by_cases hik : i' = k
        · subst hik
          simp
        · simp [hik, Ne.symm hik]
      · by_cases hik : i' = k
        · subst hik
          simp [Gt, hi']
        · simp [Gt, hi', hik]
    rw [Finset.sum_congr rfl fun i' _ => hterm i', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ k)]
  choose ℓY hℓY using hGt
  choose ℓ' hℓ' using hD
  let ℓD : Fin 10 → Fin b → Fin 3 → Fin b → Dual F W := fun j k => if j = 7 then 0 else ℓ' j k
  have hℓD : ∀ j k, pairSum β (ℓD j k) = pairSubstitute τ (Equiv.swap 2 3) Gt j k - Gt j k := by
    intro j k
    by_cases hj : j = 7
    · subst hj
      simp [ℓD, hD7]
    · simp only [ℓD, hj, ite_false]
      exact hℓ' j k
  have hsplit : ∀ h, pairExpansion β G h =
      pairExpansion β Gt h + matchingExpansion β (matchingOfCoefficients ℓY) h := by
    intro h
    rw [← pairExpansion_pairSum, ← sub_eq_iff_eq_add', ← pairExpansion_sub]
    congr 1
    funext j k
    exact (hℓY j k).symm
  have key : ∀ h, matchingExpansion β (matchingOfCoefficients ℓD +
      matchingSubstitute τ (Equiv.swap 2 3) (matchingOfCoefficients ℓY) -
        matchingOfCoefficients ℓY) h = 0 := by
    intro h
    have e := hG (Equiv.swap 2 3) h
    rw [hsplit, hsplit, pairExpansion_comp_perm β τ hτ, matchingExpansion_comp_perm β τ hτ] at e
    have eD : pairExpansion β (pairSubstitute τ (Equiv.swap 2 3) Gt) h - pairExpansion β Gt h =
        matchingExpansion β (matchingOfCoefficients ℓD) h := by
      rw [← pairExpansion_sub, ← pairExpansion_pairSum]
      congr 1
      funext j k
      exact (hℓD j k).symm
    rw [matchingExpansion_sub, matchingExpansion_add]
    linear_combination e - eD
  have hzero := hfree.2 _ key
  have hval : ∀ c, ℓD 0 i 2 c = matchingOfCoefficients ℓY 0 i c -
      ∑ c', τ c' c • matchingOfCoefficients ℓY 0 i c' := by
    intro c
    have e := congrFun (congrFun (congrFun hzero 0) i) c
    have hx : matchingMap (Equiv.swap 2 3) 0 = 0 := by decide
    have hs : ¬MatchingSwapped (Equiv.swap 2 3) 0 := by decide
    have f₁ : ¬PairFlipped (Equiv.swap 2 3) (matchingFirst 0) := by decide
    have f₂ : PairFlipped (Equiv.swap 2 3) (matchingSecond 0) := by decide
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e
    rw [matchingSubstitute_of_not_swapped τ hx hs] at e
    simp only [substitutionCoeff_of_not_pairFlipped τ f₁, substitutionCoeff_of_pairFlipped τ f₂,
      ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    have m : matchingOfCoefficients ℓD 0 i c = ℓD 0 i 2 c := by
      change ℓD 0 i 2 c + ℓD 7 c 2 i = ℓD 0 i 2 c
      simp [ℓD]
    rw [m] at e
    exact eq_sub_of_add_eq (sub_eq_zero.1 e)
  refine exists_symmetric_of_three_ne_zero hB hL hflip hβB hβ hspan h3 (G 0 i)
    (permAction_coefficient_sub_mem hfree τ hτ hG · i) (ℓD 0 i 0) (ℓD 0 i 1) β hβB
    (fun c => -matchingOfCoefficients ℓY 0 i c) ?_
  have e0 : pairSubstitute τ (Equiv.swap 2 3) Gt 0 i =
      permAction F W 3 (Equiv.swap 0 1) (G 0 i) := by
    rw [pairSubstitute_of_not_pairFlipped τ pairPerm_swap_two_three_zero
      not_pairFlipped_swap_two_three_zero, complementPerm_swap_two_three_zero]
    simp [Gt, hi]
  have eG : G 0 i = Gt 0 i := by simp [Gt, hi]
  rw [← e0, eG, ← hℓD 0 i]
  change ∑ k, pairComponent β k (ℓD 0 i k) = _
  rw [Fin.sum_univ_three]
  congr 1
  refine MultilinearMap.ext fun z => ?_
  change (∑ c, pairTerm (β c) (ℓD 0 i 2 c) 2) z =
    (∑ c, pairTerm ((β c).flip - β c) (-matchingOfCoefficients ℓY 0 i c) 2) z
  simp only [_root_.sum_apply, pairTerm_apply, hval, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub, sub_mul, mul_neg,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun c c' => β c (z (pairFst 2)) (z (pairSnd 2)) *
      (τ c' c * matchingOfCoefficients ℓY 0 i c' (z 2)))]
  have e5 : ∀ c c', β c (z (pairFst 2)) (z (pairSnd 2)) *
      (τ c' c * matchingOfCoefficients ℓY 0 i c' (z 2)) =
        τ c' c * β c (z (pairFst 2)) (z (pairSnd 2)) * matchingOfCoefficients ℓY 0 i c' (z 2) :=
    fun _ _ => by ring
  simp only [e5, hτ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]
  ring

end B0169
