module

public import B0169.PairSubstitution
public import B0169.SymmetricCoefficients

@[expose] public section

namespace B0169

open Module Finset

def sortPermFun (j : Fin 10) (x : Fin 5) : Fin 5 :=
  if x = pairFirst j then 0 else if x = pairSecond j then 1
  else ⟨(complementPosition j x).val + 2, by have := (complementPosition j x).isLt; omega⟩

def sortPermInv (j : Fin 10) : Fin 5 → Fin 5 :=
  ![pairFirst j, pairSecond j, pairComplement j 0, pairComplement j 1, pairComplement j 2]

theorem sortPermInv_sortPermFun : ∀ j x, sortPermInv j (sortPermFun j x) = x := by
  decide

theorem sortPermFun_sortPermInv : ∀ j y, sortPermFun j (sortPermInv j y) = y := by
  decide

def sortPerm (j : Fin 10) : Equiv.Perm (Fin 5) where
  toFun := sortPermFun j
  invFun := sortPermInv j
  left_inv := sortPermInv_sortPermFun j
  right_inv := sortPermFun_sortPermInv j

theorem sortPerm_apply (j : Fin 10) (x : Fin 5) : sortPerm j x = sortPermFun j x := rfl

theorem pairIndex_sortPermFun : ∀ j,
    pairIndex (sortPermFun j (pairFirst j)) (sortPermFun j (pairSecond j)) = 0 := by
  decide

theorem sortPermFun_pairFirst : ∀ j, sortPermFun j (pairFirst j) = 0 := by
  decide

theorem complementPosition_sortPermFun : ∀ j c,
    complementPosition 0 (sortPermFun j (pairComplement j c)) = c := by
  decide

def extendFun (ρ : Equiv.Perm (Fin 3)) : Fin 5 → Fin 5 :=
  ![0, 1, pairComplement 0 (ρ 0), pairComplement 0 (ρ 1), pairComplement 0 (ρ 2)]

theorem extendFun_symm_extendFun : ∀ (ρ : Equiv.Perm (Fin 3)) x,
    extendFun ρ.symm (extendFun ρ x) = x := by
  decide

theorem extendFun_extendFun_symm : ∀ (ρ : Equiv.Perm (Fin 3)) x,
    extendFun ρ (extendFun ρ.symm x) = x := by
  decide

def extendPerm (ρ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) where
  toFun := extendFun ρ
  invFun := extendFun ρ.symm
  left_inv := extendFun_symm_extendFun ρ
  right_inv := extendFun_extendFun_symm ρ

theorem extendPerm_apply (ρ : Equiv.Perm (Fin 3)) (x : Fin 5) :
    extendPerm ρ x = extendFun ρ x := rfl

theorem pairIndex_extendFun : ∀ ρ : Equiv.Perm (Fin 3),
    pairIndex (extendFun ρ 0) (extendFun ρ 1) = 0 := by
  decide

theorem extendFun_zero : ∀ ρ : Equiv.Perm (Fin 3), extendFun ρ 0 = 0 := by
  decide

theorem complementPosition_extendFun : ∀ (ρ : Equiv.Perm (Fin 3)) c,
    complementPosition 0 (extendFun ρ (pairComplement 0 c)) = ρ c := by
  decide

theorem pairPerm_sortPerm (j : Fin 10) : pairPerm (sortPerm j) j = 0 := by
  rw [pairPerm_apply, pairMap, sortPerm_apply, sortPerm_apply]
  exact pairIndex_sortPermFun j

theorem not_pairFlipped_sortPerm (j : Fin 10) : ¬PairFlipped (sortPerm j) j := by
  intro h
  apply h
  change sortPermFun j (pairFirst j) = pairFirst (pairPerm (sortPerm j) j)
  rw [pairPerm_sortPerm, sortPermFun_pairFirst]
  rfl

theorem complementPerm_sortPerm (j : Fin 10) : complementPerm (sortPerm j) j = 1 := by
  refine Equiv.ext fun c => ?_
  change complementPosition (pairPerm (sortPerm j) j) (sortPermFun j (pairComplement j c)) = c
  rw [pairPerm_sortPerm]
  exact complementPosition_sortPermFun j c

theorem pairPerm_swap : pairPerm (Equiv.swap 0 1) 0 = 0 := by
  rw [pairPerm_apply]
  decide

theorem pairFlipped_swap : PairFlipped (Equiv.swap 0 1) 0 := by
  decide

theorem complementPerm_swap : complementPerm (Equiv.swap 0 1) 0 = 1 :=
  Equiv.ext fun c => by
    change complementMap (Equiv.swap 0 1) 0 c = c
    revert c
    decide

theorem pairPerm_extendPerm (ρ : Equiv.Perm (Fin 3)) : pairPerm (extendPerm ρ) 0 = 0 := by
  rw [pairPerm_apply, pairMap, extendPerm_apply, extendPerm_apply]
  exact pairIndex_extendFun ρ

theorem not_pairFlipped_extendPerm (ρ : Equiv.Perm (Fin 3)) : ¬PairFlipped (extendPerm ρ) 0 := by
  intro h
  apply h
  change extendFun ρ 0 = pairFirst (pairPerm (extendPerm ρ) 0)
  rw [pairPerm_extendPerm, extendFun_zero]
  rfl

theorem complementPerm_extendPerm (ρ : Equiv.Perm (Fin 3)) :
    complementPerm (extendPerm ρ) 0 = ρ := by
  refine Equiv.ext fun c => ?_
  change complementPosition (pairPerm (extendPerm ρ) 0) (extendFun ρ (pairComplement 0 c)) = ρ c
  rw [pairPerm_extendPerm]
  exact complementPosition_extendFun ρ c

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

theorem pairSubstitute_of_not_pairFlipped (τ : Fin b → Fin b → F) {σ : Equiv.Perm (Fin 5)}
    {j j' : Fin 10} (hj : pairPerm σ j = j') (hf : ¬PairFlipped σ j)
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (k : Fin b) :
    pairSubstitute τ σ G j' k = permAction F W 3 (complementPerm σ j) (G j k) := by
  subst hj
  simp only [pairSubstitute, Equiv.symm_apply_apply, substitutionCoeff, ite_eq_right hf,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pairSubstitute_of_pairFlipped (τ : Fin b → Fin b → F) {σ : Equiv.Perm (Fin 5)}
    {j j' : Fin 10} (hj : pairPerm σ j = j') (hf : PairFlipped σ j)
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (k : Fin b) :
    pairSubstitute τ σ G j' k = ∑ i, τ i k • permAction F W 3 (complementPerm σ j) (G j i) := by
  subst hj
  simp only [pairSubstitute, Equiv.symm_apply_apply, substitutionCoeff, ite_eq_left hf]

variable {β : Fin b → W →ₗ[F] W →ₗ[F] F} (hfree : FreeCoordinates β) (τ : Fin b → Fin b → F)
  (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F}
  (hG : ∀ (σ : Equiv.Perm (Fin 5)) h, pairExpansion β G (h ∘ σ) = pairExpansion β G h)

include hfree hτ hG

theorem pairSubstitute_sub_mem (σ : Equiv.Perm (Fin 5)) (j : Fin 10) (k : Fin b) :
    pairSubstitute τ σ G j k - G j k ∈ LinearMap.range (pairSum β) :=
  sub_mem_of_pairExpansion_eq hfree (fun h => by rw [← pairExpansion_comp_perm β τ hτ, hG]) j k

theorem coefficient_sub_mem (j : Fin 10) (i : Fin b) :
    G j i - G 0 i ∈ LinearMap.range (pairSum β) := by
  have e := pairSubstitute_sub_mem hfree τ hτ hG (sortPerm j) 0 i
  rwa [pairSubstitute_of_not_pairFlipped τ (pairPerm_sortPerm j) (not_pairFlipped_sortPerm j),
    complementPerm_sortPerm, map_one, one_apply_eq_self] at e

theorem flip_coefficient_sub_mem (k : Fin b) :
    ∑ i, τ i k • G 0 i - G 0 k ∈ LinearMap.range (pairSum β) := by
  have e := pairSubstitute_sub_mem hfree τ hτ hG (Equiv.swap 0 1) 0 k
  rw [pairSubstitute_of_pairFlipped τ pairPerm_swap pairFlipped_swap, complementPerm_swap,
    map_one] at e
  simpa only [one_apply_eq_self] using e

theorem permAction_coefficient_sub_mem (ρ : Equiv.Perm (Fin 3)) (i : Fin b) :
    permAction F W 3 ρ (G 0 i) - G 0 i ∈ LinearMap.range (pairSum β) := by
  have e := pairSubstitute_sub_mem hfree τ hτ hG (extendPerm ρ) 0 i
  rwa [pairSubstitute_of_not_pairFlipped τ (pairPerm_extendPerm ρ)
    (not_pairFlipped_extendPerm ρ), complementPerm_extendPerm] at e

theorem coefficient_mem_of_le {s : ℕ}
    (hsym : ∀ a : Fin b → F, (∑ i, a i • β i).flip = ∑ i, a i • β i →
      ∃ a' : Fin b → F, (∀ j : Fin b, s ≤ j.val → a' j = 0) ∧
        ∑ i, a i • β i = ∑ i, a' i • β i)
    (hβ : LinearIndependent F β) (i : Fin b) (hi : s ≤ i.val) :
    G 0 i ∈ LinearMap.range (pairSum β) := by
  have h := eq_zero_of_flip_invariant β hβ τ hτ hsym
    (fun i => Submodule.Quotient.mk (p := LinearMap.range (pairSum β)) (G 0 i))
    (fun k => by
      rw [← (Submodule.Quotient.eq _).2 (flip_coefficient_sub_mem hfree τ hτ hG k)]
      simp only [← Submodule.mkQ_apply, map_sum, map_smul]) i hi
  exact (Submodule.Quotient.mk_eq_zero _).1 h

end B0169
