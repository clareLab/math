module

public import B0162.HashingMoment
public import B0162.LinearCover
public import B0162.RowFull
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0162

open Finset Matrix

variable {n : ℕ}

def tupleLinearMap {t : ℕ} (B : Fin t → Fin n → ZMod 2) :
    (Fin t → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2 where
  toFun := tupleCombination B
  map_add' u w := by simp [tupleCombination, add_smul, sum_add_distrib]
  map_smul' a u := by simp [tupleCombination, smul_sum, smul_smul]

theorem tupleLinearMap_apply {t : ℕ} (B : Fin t → Fin n → ZMod 2) (u : Fin t → ZMod 2) :
    tupleLinearMap B u = tupleCombination B u := rfl

theorem two_pow_le_mul_card_agree {q d t : ℕ} (Q : Fin q → (Fin n → ZMod 2) → ZMod 2)
    (hQ : ∀ k, Q k ∈ reedMuller (Fin n) d) (B : (Fin t → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2)
    (x₀ : Fin n → ZMod 2) :
    2 ^ n ≤ 2 ^ (d * (q * reedMullerDim t d)) *
      (univ.filter fun x => ∀ k z, Q k (x + B z) = Q k (x₀ + B z)).card := by
  classical
  let T := {U : Finset (Fin t) // U.card ≤ d}
  let factor : Fin q × T → (Fin n → ZMod 2) → ZMod 2 := fun p x =>
    1 + Q p.1 (x + B (indicatorVector p.2.1)) + Q p.1 (x₀ + B (indicatorVector p.2.1))
  let h : (Fin n → ZMod 2) → ZMod 2 := ∏ p, factor p
  have hfac : ∀ p, factor p ∈ reedMuller (Fin n) d := fun p =>
    add_mem (add_mem (const_mem d 1) (translate_mem (B (indicatorVector p.2.1)) (hQ p.1)))
      (const_mem d (Q p.1 (x₀ + B (indicatorVector p.2.1))))
  have hh : h ∈ reedMuller (Fin n) (d * (univ : Finset (Fin q × T)).card) :=
    prod_mem univ fun p _ => hfac p
  have hcard : (univ : Finset (Fin q × T)).card = q * reedMullerDim t d := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    have : Fintype.card T = reedMullerDim t d := by
      simpa using card_finset_card_le (J := Fin t) d
    rw [this]
  have hval : ∀ x, h x = 1 ↔ ∀ p, factor p x = 1 := fun x => by
    change (∏ p, factor p) x = 1 ↔ _
    rw [Finset.prod_apply]
    exact (monomialFunction_eq_one_iff univ fun p => factor p x).trans (by simp)
  have hx₀1 : h x₀ = 1 := (hval x₀).2 fun p => by
    change 1 + _ + _ = 1
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsub : (univ.filter fun x => h x = 1) ⊆
      univ.filter fun x => ∀ k z, Q k (x + B z) = Q k (x₀ + B z) := by
    intro x hx
    have hx' := (hval x).1 (mem_filter.1 hx).2
    simp only [mem_filter, mem_univ, true_and]
    intro k
    have hG : (fun z => Q k (x + B z) + Q k (x₀ + B z)) = 0 := by
      refine eq_zero_of_mem_reedMuller_of_vanishes
        (add_mem (affine_comp_mem B x (hQ _)) (affine_comp_mem B x₀ (hQ _))) fun U hU => ?_
      have h1 : factor (k, ⟨U, hU⟩) x = 1 := hx' _
      change 1 + _ + _ = 1 at h1
      rw [add_assoc, add_eq_left] at h1
      exact h1
    intro z
    exact zmod_two_eq_of_add_eq_zero (congrFun hG z)
  have hne : h ≠ 0 := fun h0 => by
    have := congrFun h0 x₀
    rw [hx₀1] at this
    exact one_ne_zero this
  calc 2 ^ n ≤ 2 ^ (d * (univ : Finset (Fin q × T)).card) * (univ.filter fun x => h x = 1).card :=
        two_pow_le_mul_card hh hne
    _ ≤ _ := by
      rw [hcard]
      exact Nat.mul_le_mul_left _ (card_le_card hsub)

theorem card_combination_vanish {m q : ℕ} {a : Fin m → ZMod 2} (ha : a ≠ 0) :
    (univ.filter fun ρ : Fin q → Fin m → ZMod 2 => ∀ k, ∑ i, ρ k i * a i = 0).card * 2 ^ q =
      2 ^ (m * q) := by
  classical
  have h := card_dotProduct_eq_zero (F := ZMod 2) ha
  rw [ZMod.card] at h
  have hK : (univ.filter fun ρ : Fin q → Fin m → ZMod 2 => ∀ k, ∑ i, ρ k i * a i = 0) =
      Fintype.piFinset fun _ => univ.filter fun α : Fin m → ZMod 2 => α ⬝ᵥ a = 0 := by
    ext ρ
    rw [Fintype.mem_piFinset]
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [hK, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow,
    mul_comm _ 2, h, ← pow_mul]

theorem exists_combination_card_le {ι : Type*} {m : ℕ} (q : ℕ)
    (P : Fin m → (Fin n → ZMod 2) → ZMod 2) (y : ι → Fin n → ZMod 2) (S : Finset ι)
    (hS : ∀ w ∈ S, ∃ i, P i (y w) ≠ 0) :
    ∃ ρ : Fin q → Fin m → ZMod 2,
      (S.filter fun w => ∀ k, ∑ i, ρ k i * P i (y w) = 0).card * 2 ^ q ≤ S.card := by
  classical
  have hsum : ∑ ρ : Fin q → Fin m → ZMod 2,
      (S.filter fun w => ∀ k, ∑ i, ρ k i * P i (y w) = 0).card * 2 ^ q =
        S.card * 2 ^ (m * q) := by
    rw [← sum_mul]
    simp only [card_filter]
    rw [sum_comm, sum_mul]
    rw [sum_congr rfl fun w hw => ?_, sum_const, smul_eq_mul]
    have ha : (fun i => P i (y w)) ≠ 0 := by
      obtain ⟨i, hi⟩ := hS w hw
      exact fun h => hi (congrFun h i)
    rw [← card_filter]
    exact card_combination_vanish ha
  have hc : Fintype.card (Fin q → Fin m → ZMod 2) = 2 ^ (m * q) := by
    simp [ZMod.card, ← pow_mul]
  obtain ⟨ρ, -, hρ⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin q → Fin m → ZMod 2)))
    (f := fun ρ : Fin q → Fin m → ZMod 2 =>
      (S.filter fun w => ∀ k, ∑ i, ρ k i * P i (y w) = 0).card * 2 ^ q)
    (g := fun _ => S.card) univ_nonempty (by
      rw [hsum, sum_const, card_univ, hc, smul_eq_mul]
      exact le_of_eq (mul_comm _ _))
  exact ⟨ρ, hρ⟩

theorem combination_mem {m d q : ℕ} {P : Fin m → (Fin n → ZMod 2) → ZMod 2}
    (hP : ∀ i, P i ∈ reedMuller (Fin n) d) (ρ : Fin q → Fin m → ZMod 2) (k : Fin q) :
    (fun x => ∑ i, ρ k i * P i x) ∈ reedMuller (Fin n) d := by
  have : (fun x => ∑ i, ρ k i * P i x) = ∑ i, ρ k i • P i := by
    funext x
    simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hP i)

end B0162
