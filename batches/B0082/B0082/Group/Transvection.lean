module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace B0082

open scoped Polynomial
open Matrix

variable {F : Type*} [Field F]

def factorRow : Bool → Fin 2
  | true => 0
  | false => 1

def factorCol : Bool → Fin 2
  | true => 1
  | false => 0

theorem factorRow_eq_factorCol {τ τ' : Bool} (h : τ ≠ τ') : factorRow τ' = factorCol τ := by
  cases τ <;> cases τ' <;> simp_all [factorRow, factorCol]

noncomputable def factor (τ : Bool) (c : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  transvection (factorRow τ) (factorCol τ) (Polynomial.C c * Polynomial.X)

noncomputable def partialProduct (τ : ℕ → Bool) (c : ℕ → F) : ℕ → Matrix (Fin 2) (Fin 2) F[X]
  | 0 => 1
  | n + 1 => partialProduct τ c n * factor (τ n) (c n)

open Classical in
noncomputable def nonzeroCount (c : ℕ → F) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => c i ≠ 0).card

open Classical in
theorem nonzeroCount_succ (c : ℕ → F) (n : ℕ) :
    nonzeroCount c (n + 1) = nonzeroCount c n + if c n ≠ 0 then 1 else 0 := by
  unfold nonzeroCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem coeff_mul_factor (W : Matrix (Fin 2) (Fin 2) F[X]) (τ : Bool) (c : F) (a b : Fin 2)
    (k : ℕ) :
    ((W * factor τ c) a b).coeff (k + 1) = (W a b).coeff (k + 1) +
      if b = factorCol τ then c * (W a (factorRow τ)).coeff k else 0 := by
  unfold factor
  by_cases hb : b = factorCol τ
  · subst hb
    rw [mul_transvection_apply_same, ite_eq_left rfl, Polynomial.coeff_add, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hb, ite_eq_right hb, add_zero]

theorem factor_zero (τ : Bool) : factor τ (0 : F) = 1 := by
  simp [factor]

theorem coeff_one_matrix (a b : Fin 2) (k : ℕ) (hk : k ≠ 0) :
    ((1 : Matrix (Fin 2) (Fin 2) F[X]) a b).coeff k = 0 := by
  by_cases hab : a = b
  · subst hab
    rw [one_apply_eq, Polynomial.coeff_one, ite_eq_right hk]
  · rw [one_apply_ne hab, Polynomial.coeff_zero]

theorem partialProduct_coeff (τ : ℕ → Bool) (c : ℕ → F) (N : ℕ)
    (halt : ∀ i j, i < j → j < N → c i ≠ 0 → c j ≠ 0 → (∀ k, i < k → k < j → c k = 0) →
      τ i ≠ τ j) :
    ∀ n, n ≤ N →
      (∀ k, nonzeroCount c n < k → ∀ a b, ((partialProduct τ c n) a b).coeff k = 0) ∧
      (nonzeroCount c n = 0 → partialProduct τ c n = 1) ∧
      (0 < nonzeroCount c n → ∃ i₀ < n, c i₀ ≠ 0 ∧ (∀ k, i₀ < k → k < n → c k = 0) ∧
        ∃ κ : F, κ ≠ 0 ∧ ∃ r : Fin 2, ∀ a b,
          ((partialProduct τ c n) a b).coeff (nonzeroCount c n) =
            if a = r ∧ b = factorCol (τ i₀) then κ else 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun k hk a b => ?_, fun _ => rfl, fun h => by simp [nonzeroCount] at h⟩
    exact coeff_one_matrix a b k (by simp [nonzeroCount] at hk; omega)
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    by_cases hc : c n = 0
    · have hP : partialProduct τ c (n + 1) = partialProduct τ c n := by
        rw [show partialProduct τ c (n + 1) = partialProduct τ c n * factor (τ n) (c n) from rfl,
          hc, factor_zero, Matrix.mul_one]
      have hN : nonzeroCount c (n + 1) = nonzeroCount c n := by
        rw [nonzeroCount_succ, ite_eq_right (not_not.2 hc), add_zero]
      rw [hP, hN]
      refine ⟨ih1, ih2, fun h => ?_⟩
      obtain ⟨i₀, hi₀, hci₀, hgap, rest⟩ := ih3 h
      refine ⟨i₀, by omega, hci₀, fun k hk1 hk2 => ?_, rest⟩
      rcases Nat.lt_or_ge k n with hk | hk
      · exact hgap k hk1 hk
      · rw [show k = n by omega]
        exact hc
    · have hN : nonzeroCount c (n + 1) = nonzeroCount c n + 1 := by
        rw [nonzeroCount_succ, ite_eq_left hc]
      rw [hN]
      have hstep : ∀ k a b, ((partialProduct τ c (n + 1)) a b).coeff (k + 1) =
          ((partialProduct τ c n) a b).coeff (k + 1) +
            if b = factorCol (τ n) then c n * ((partialProduct τ c n) a (factorRow (τ n))).coeff k
            else 0 := fun k a b => by
        rw [show partialProduct τ c (n + 1) = partialProduct τ c n * factor (τ n) (c n) from rfl,
          coeff_mul_factor]
      refine ⟨fun k hk a b => ?_, fun h => absurd h (by omega), fun _ => ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hstep, ih1 (k' + 1) (by omega), ih1 k' (by omega)]
        simp
      · refine ⟨n, by omega, hc, fun k hk1 hk2 => absurd hk2 (by omega), ?_⟩
        rcases Nat.eq_zero_or_pos (nonzeroCount c n) with h0 | hpos
        · refine ⟨c n, hc, factorRow (τ n), fun a b => ?_⟩
          rw [hstep, ih1 (nonzeroCount c n + 1) (by omega), ih2 h0, h0, zero_add]
          by_cases ha : a = factorRow (τ n)
          · subst ha
            by_cases hb : b = factorCol (τ n)
            · subst hb
              simp
            · simp [hb]
          · simp [ha, one_apply_ne ha]
        · obtain ⟨i₀, hi₀, hci₀, hgap, κ, hκ, r, hr⟩ := ih3 hpos
          have hτ : τ i₀ ≠ τ n := halt i₀ n hi₀ (by omega) hci₀ hc hgap
          refine ⟨c n * κ, mul_ne_zero hc hκ, r, fun a b => ?_⟩
          rw [hstep, ih1 (nonzeroCount c n + 1) (by omega), hr, factorRow_eq_factorCol hτ,
            zero_add]
          by_cases ha : a = r
          · subst ha
            by_cases hb : b = factorCol (τ n)
            · subst hb
              simp
            · simp [hb]
          · simp [ha]

theorem le_nonzeroCount (τ : ℕ → Bool) (c : ℕ → F) (N : ℕ)
    (halt : ∀ i j, i < j → j < N → c i ≠ 0 → c j ≠ 0 → (∀ k, i < k → k < j → c k = 0) →
      τ i ≠ τ j)
    (m : ℕ) (hpos : 0 < nonzeroCount c N)
    (hW : ∀ k < m, ∀ a b, ((partialProduct τ c N) a b).coeff k =
      ((1 : Matrix (Fin 2) (Fin 2) F[X]) a b).coeff k) :
    m ≤ nonzeroCount c N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, _, h3⟩ := partialProduct_coeff τ c N halt N le_rfl
  obtain ⟨i₀, _, _, _, κ, hκ, r, hr⟩ := h3 hpos
  have h := hW _ hlt r (factorCol (τ i₀))
  rw [hr, ite_eq_left ⟨rfl, rfl⟩, coeff_one_matrix _ _ _ (by omega)] at h
  exact hκ h

end B0082
