module

public import B0166.Examples.PowerPairs
public import B0166.Examples.MissingRoot
public import B0166.Product.Ring

@[expose] public section

noncomputable section

namespace B0166

open Module Finset ChainSemigroup

theorem pow_add_of_mul_eq_zero {R : Type*} [CommRing R] {x y : R} (h : x * y = 0) {n : ℕ}
    (hn : 1 ≤ n) : (x + y) ^ n = x ^ n + y ^ n := by
  rw [add_pow, Finset.sum_eq_add_of_mem n 0 (by simp) (by simp) (by omega)]
  · simp
  · intro m hm hmm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have e : x ^ m * y ^ (n - m) = (x ^ (m - 1) * y ^ (n - m - 1)) * (x * y) := by
      rw [show x ^ m = x ^ (m - 1) * x by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        show y ^ (n - m) = y ^ (n - m - 1) * y by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    rw [e, h, mul_zero, zero_mul]

variable {F : Type} [Field F] (n : ℕ)

def chainVec (k : Fin 3) (i : Fin (n + 1)) :
    ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1)) :=
  contractedOf F (ChainSemigroup.mk k i)

def chainCoord (k : Fin 3) (i : Fin (n + 1)) :
    ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1)) →ₗ[F] F :=
  Finsupp.lapply ⟨ChainSemigroup.mk k i, mk_ne_zero k i⟩

variable {n}

theorem chainCoord_chainVec (k k' : Fin 3) (i i' : Fin (n + 1)) :
    chainCoord (F := F) n k' i' (chainVec n k i) = if k' = k ∧ i' = i then 1 else 0 := by
  rw [chainCoord, Finsupp.lapply_apply, chainVec, coeff_contractedOf _ (mk_ne_zero _ _)]
  simp only [ChainSemigroup.mk.injEq]

theorem chainVec_mul (k k' : Fin 3) (i i' : Fin (n + 1)) :
    contractedProduct F (ChainSemigroup 3 (n + 1)) (chainVec n k i) (chainVec n k' i') =
      if h : k = k' ∧ i.val + i'.val + 1 < n + 1 then chainVec n k ⟨_, h.2⟩ else 0 := by
  rw [chainVec, chainVec, contractedProduct_of, mk_mul_mk]
  split_ifs
  · rfl
  · exact contractedOf_zero

theorem product_coord_zero (x y : ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1)))
    (k : Fin 3) : chainCoord n k ⟨0, by omega⟩ (contractedProduct F _ x y) = 0 := by
  induction x using contracted_induction with
  | h0 => simp
  | hadd f g hf hg => rw [map_add, LinearMap.add_apply, map_add, hf, hg, add_zero]
  | hsmul c s hs =>
    rw [map_smul, LinearMap.smul_apply, map_smul]
    suffices H : chainCoord n k ⟨0, by omega⟩
        (contractedProduct F _ (contractedOf F s) y) = 0 by
      rw [H, smul_zero]
    induction y using contracted_induction with
    | h0 => simp
    | hadd f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | hsmul c' t ht =>
      rw [map_smul, map_smul, contractedProduct_of]
      cases s with
      | zero => exact absurd rfl hs
      | mk k₁ i₁ =>
        cases t with
        | zero => exact absurd rfl ht
        | mk k₂ i₂ =>
          rw [mk_mul_mk]
          split_ifs with h
          · rw [← chainVec, chainCoord_chainVec, ite_eq_right]
            · simp
            · rintro ⟨-, h'⟩
              have := congrArg Fin.val h'
              simp at this
          · rw [show (ChainSemigroup.zero : ChainSemigroup 3 (n + 1)) = 0 from rfl,
              contractedOf_zero]
            simp

theorem product_chainVec_top (x : ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1)))
    (k : Fin 3) : contractedProduct F _ x (chainVec n k ⟨n, by omega⟩) = 0 := by
  induction x using contracted_induction with
  | h0 => simp
  | hadd f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
  | hsmul c s hs =>
    rw [map_smul, LinearMap.smul_apply, chainVec, contractedProduct_of]
    cases s with
    | zero => exact absurd rfl hs
    | mk k₁ i₁ =>
      rw [mk_mul_mk, dite_eq_right (fun h => by simp only at h; omega),
        show (ChainSemigroup.zero : ChainSemigroup 3 (n + 1)) = 0 from rfl, contractedOf_zero,
        smul_zero]

theorem product_chainVec_pre (hn : 1 ≤ n)
    (x : ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1))) (k : Fin 3) :
    contractedProduct F _ x (chainVec n k ⟨n - 1, by omega⟩) =
      chainCoord n k ⟨0, by omega⟩ x • chainVec n k ⟨n, by omega⟩ := by
  induction x using contracted_induction with
  | h0 => simp
  | hadd f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, map_add, add_smul]
  | hsmul c s hs =>
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_assoc]
    congr 1
    cases s with
    | zero => exact absurd rfl hs
    | mk k₁ i₁ =>
      rw [← chainVec, chainVec_mul, chainCoord_chainVec]
      by_cases hk : k₁ = k ∧ i₁.val = 0
      · obtain ⟨rfl, hi⟩ := hk
        rw [dite_eq_left ⟨rfl, by simp only; omega⟩, ite_eq_left ⟨rfl, Fin.ext hi.symm⟩,
          one_smul]
        exact congrArg (chainVec n k₁) (Fin.ext (by simp only; omega))
      · rw [dite_eq_right, ite_eq_right, zero_smul]
        · rintro ⟨h1, h2⟩
          exact hk ⟨h1.symm, by rw [← h2]⟩
        · rintro ⟨h1, h2⟩
          exact hk ⟨h1, by simp only at h2; omega⟩

end B0166
