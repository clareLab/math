module

public import B0090.UpperBound
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace B0090

open Module

theorem exists_pow_two_le_le_two_mul {n t : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ t) :
    ∃ i ≤ t, 2 ^ i ≤ n ∧ n ≤ 2 * 2 ^ i := by
  have hn : n ≠ 0 := by omega
  refine ⟨Nat.log 2 n, ?_, Nat.pow_log_le_self 2 hn, ?_⟩
  · have h3 : n < 2 ^ (t + 1) := by rw [pow_succ]; omega
    have := Nat.log_lt_of_lt_pow hn h3
    omega
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ] at this
    omega

theorem ExistsSurjectiveTuple.exists_pow_two {K : Type*} [Field K] {Y Z V ι Θ : Type*}
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] [Nontrivial Z] [AddCommGroup V]
    [Module K V] [Fintype ι] {F : ι → V →ₗ[K] Y} {P : Θ → Y →ₗ[K] Z} {t n D : ℕ}
    (h : ExistsSurjectiveTuple F P n) (ht : Fintype.card ι ≤ 2 ^ t) (hV : 0 < finrank K V)
    (hD : finrank K V ≤ D * n) :
    ∃ i ≤ t, ExistsSurjectiveTuple F P (2 ^ i) ∧ finrank K V ≤ D * (2 * 2 ^ i) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hD; omega
  obtain ⟨i, hi, h1, h2⟩ := exists_pow_two_le_le_two_mul hn (h.le_card.trans ht)
  exact ⟨i, hi, h.mono h1, hD.trans (Nat.mul_le_mul_left D h2)⟩

variable {K : Type*} [Field K] {M : Type*} [Fintype M] [DecidableEq M]

theorem isSurjectiveUpToFactor_intMulVec [CharZero K] {t : ℕ} (ht : Fintype.card M ≤ 2 ^ t) :
    IsSurjectiveUpToFactor (Y := M → K) (Zs := fun i : Fin (t + 1) => Fin (2 ^ (i : ℕ)) → K)
      (Θs := fun i : Fin (t + 1) => Matrix (Fin (2 ^ (i : ℕ))) M ℤ)
      (fun _ A => intMulVec (K := K) A) 2 := by
  intro W hW
  have hWle : finrank K W ≤ 2 ^ t := (Submodule.finrank_le W).trans
    (by rw [Module.finrank_fintype_fun_eq_card]; exact ht)
  obtain ⟨i, hi, h1, h2⟩ := exists_pow_two_le_le_two_mul hW hWle
  obtain ⟨σ, hσ⟩ := exists_selection_surjective W h1
  refine ⟨⟨i, by omega⟩, ?_, selectionMatrix σ, hσ⟩
  simpa [Module.finrank_fintype_fun_eq_card] using h2

theorem isSurjectiveUpToFactor_intMulMulTranspose [CharZero K] {t : ℕ}
    (ht : Fintype.card M ≤ 2 ^ t) :
    IsSurjectiveUpToFactor (Y := M → M → K)
      (Zs := fun ij : Fin (t + 1) × Fin (t + 1) =>
        Fin (2 ^ (ij.1 : ℕ)) → Fin (2 ^ (ij.2 : ℕ)) → K)
      (Θs := fun ij : Fin (t + 1) × Fin (t + 1) =>
        Matrix (Fin (2 ^ (ij.1 : ℕ))) M ℤ × Matrix (Fin (2 ^ (ij.2 : ℕ))) M ℤ)
      (fun _ A => intMulMulTranspose (K := K) A.1 A.2) (4 * (t + 1)) := by
  intro W hW
  obtain ⟨j, n, hn, hdim⟩ := exists_existsSurjectiveTuple_card_mul
    (Zs := fun i : Fin (t + 1) => Fin (2 ^ (i : ℕ)) → K)
    (Θs := fun i : Fin (t + 1) => Matrix (Fin (2 ^ (i : ℕ))) M ℤ)
    (P := fun _ A => intMulVec (K := K) A)
    (fun j => isPolynomialPathConnected_intMulVec (2 ^ (j : ℕ)))
    (isSurjectiveUpToFactor_intMulVec ht) W (slices W) (jointlyInjective_slices W)
  have hdim' : finrank K W ≤ (t + 1) * 2 * 2 ^ (j : ℕ) * n := hdim.trans (le_of_eq (by
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card]))
  have : Nontrivial (Fin (2 ^ (j : ℕ)) → K) := by
    have : Nonempty (Fin (2 ^ (j : ℕ))) := ⟨⟨0, by positivity⟩⟩
    infer_instance
  obtain ⟨i, hi, ⟨s, A', hs⟩, h2⟩ := hn.exists_pow_two ht hW hdim'
  refine ⟨(⟨i, by omega⟩, j), ?_, (selectionMatrix s, A'), fun z => ?_⟩
  · show finrank K W ≤ 4 * (t + 1) * finrank K (Fin (2 ^ i) → Fin (2 ^ (j : ℕ)) → K)
    simp only [finrank_fun_fun, Fintype.card_fin]
    calc finrank K W ≤ (t + 1) * 2 * 2 ^ (j : ℕ) * (2 * 2 ^ i) := h2
      _ = 4 * (t + 1) * (2 ^ i * 2 ^ (j : ℕ)) := by ring
  · obtain ⟨y, hy⟩ := hs z
    refine ⟨y.1, y.2, funext fun l => ?_⟩
    show intMulMulTranspose (K := K) (selectionMatrix s) A' y.1 l = z l
    rw [intMulMulTranspose_selectionMatrix]
    exact congrFun hy l

theorem dyadicBoxCompression : Statements.DyadicBoxCompression := by
  intro K _ _ t M _ ht U hU
  classical
  obtain ⟨⟨b, c⟩, n, hn, hdim⟩ := exists_existsSurjectiveTuple_card_mul
    (Zs := fun ij : Fin (t + 1) × Fin (t + 1) =>
      Fin (2 ^ (ij.1 : ℕ)) → Fin (2 ^ (ij.2 : ℕ)) → K)
    (Θs := fun ij : Fin (t + 1) × Fin (t + 1) =>
      Matrix (Fin (2 ^ (ij.1 : ℕ))) M ℤ × Matrix (Fin (2 ^ (ij.2 : ℕ))) M ℤ)
    (P := fun _ A => intMulMulTranspose (K := K) A.1 A.2)
    (fun ij => isPolynomialPathConnected_intMulMulTranspose (2 ^ (ij.1 : ℕ)) (2 ^ (ij.2 : ℕ)))
    (isSurjectiveUpToFactor_intMulMulTranspose ht) U (slices U) (jointlyInjective_slices U)
  have hdim' : finrank K U ≤
      (t + 1) * (t + 1) * (4 * (t + 1)) * (2 ^ (b : ℕ) * 2 ^ (c : ℕ)) * n := by
    refine hdim.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, finrank_fun_fun]
  have : Nontrivial (Fin (2 ^ (b : ℕ)) → Fin (2 ^ (c : ℕ)) → K) := by
    have : Nonempty (Fin (2 ^ (b : ℕ))) := ⟨⟨0, by positivity⟩⟩
    have : Nonempty (Fin (2 ^ (c : ℕ))) := ⟨⟨0, by positivity⟩⟩
    infer_instance
  obtain ⟨a, ha, ⟨σ, BC, hs⟩, h2⟩ := hn.exists_pow_two ht hU hdim'
  refine ⟨a, b, c, ha, by omega, by omega, σ, BC.1, BC.2, injective_of_surjective_pi hs, ?_,
    fun z => ?_⟩
  · calc finrank K U ≤
          (t + 1) * (t + 1) * (4 * (t + 1)) * (2 ^ (b : ℕ) * 2 ^ (c : ℕ)) * (2 * 2 ^ a) := h2
      _ = 8 * (t + 1) ^ 3 * 2 ^ (a + b + c) := by rw [pow_add, pow_add]; ring
  · obtain ⟨x, hx⟩ := hs z
    exact ⟨x, by rw [← hx]; rfl⟩

end B0090
