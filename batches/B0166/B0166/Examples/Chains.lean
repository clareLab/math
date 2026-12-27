module

public import B0166.Contracted.Basic
public import B0166.Product.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section

namespace B0166

open Module Finset

inductive ChainSemigroup (d n : ℕ)
  | zero
  | mk (k : Fin d) (i : Fin n)
  deriving DecidableEq

namespace ChainSemigroup

variable {d n : ℕ}

def mul : ChainSemigroup d n → ChainSemigroup d n → ChainSemigroup d n
  | mk k i, mk k' i' =>
    if h : k = k' ∧ i.val + i'.val + 1 < n then mk k ⟨i.val + i'.val + 1, h.2⟩ else zero
  | _, _ => zero

instance : Mul (ChainSemigroup d n) := ⟨mul⟩

instance : Zero (ChainSemigroup d n) := ⟨zero⟩

theorem zero_eq : (0 : ChainSemigroup d n) = zero := rfl

@[simp] theorem zero_mul' (a : ChainSemigroup d n) : zero * a = zero := by
  cases a <;> rfl

@[simp] theorem mul_zero' (a : ChainSemigroup d n) : a * zero = zero := by
  cases a <;> rfl

theorem mk_mul_mk (k k' : Fin d) (i i' : Fin n) :
    mk k i * mk k' i' = if h : k = k' ∧ i.val + i'.val + 1 < n then mk k ⟨_, h.2⟩ else zero :=
  rfl

theorem mul_assoc' (a b c : ChainSemigroup d n) : a * b * c = a * (b * c) := by
  cases a with
  | zero => rfl
  | mk k i =>
    cases b with
    | zero => rfl
    | mk k' i' =>
      cases c with
      | zero => simp only [mul_zero']
      | mk k'' i'' =>
        rw [mk_mul_mk k k' i i', mk_mul_mk k' k'' i' i'']
        by_cases h1 : k = k' ∧ i.val + i'.val + 1 < n
        · rw [dite_eq_left h1]
          by_cases h2 : k' = k'' ∧ i'.val + i''.val + 1 < n
          · rw [dite_eq_left h2, mk_mul_mk, mk_mul_mk]
            obtain ⟨rfl, h1'⟩ := h1
            obtain ⟨rfl, h2'⟩ := h2
            by_cases h3 : i.val + i'.val + 1 + i''.val + 1 < n
            · rw [dite_eq_left ⟨rfl, h3⟩, dite_eq_left ⟨rfl, by simp only; omega⟩]
              exact congrArg (mk k) (Fin.ext (by simp only; omega))
            · rw [dite_eq_right (fun h => h3 h.2), dite_eq_right]
              rintro ⟨-, h⟩
              exact h3 (by simp only at h; omega)
          · rw [dite_eq_right h2, mul_zero', mk_mul_mk, dite_eq_right]
            rintro ⟨h, h'⟩
            exact h2 ⟨h1.1.symm.trans h, by simp only at h'; omega⟩
        · rw [dite_eq_right h1, zero_mul']
          by_cases h2 : k' = k'' ∧ i'.val + i''.val + 1 < n
          · rw [dite_eq_left h2, mk_mul_mk, dite_eq_right]
            rintro ⟨h, h'⟩
            exact h1 ⟨h, by simp only at h'; omega⟩
          · rw [dite_eq_right h2, mul_zero']

theorem mul_comm' (a b : ChainSemigroup d n) : a * b = b * a := by
  cases a with
  | zero => simp only [zero_mul', mul_zero']
  | mk k i =>
    cases b with
    | zero => simp only [zero_mul', mul_zero']
    | mk k' i' =>
      rw [mk_mul_mk, mk_mul_mk]
      by_cases h : k = k' ∧ i.val + i'.val + 1 < n
      · obtain ⟨rfl, h2⟩ := h
        rw [dite_eq_left ⟨rfl, h2⟩, dite_eq_left ⟨rfl, by omega⟩]
        exact congrArg (mk k) (Fin.ext (by simp only; omega))
      · rw [dite_eq_right h, dite_eq_right]
        rintro ⟨h1, h2⟩
        exact h ⟨h1.symm, by omega⟩

instance : SemigroupWithZero (ChainSemigroup d n) where
  mul_assoc := mul_assoc'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

instance : IsMulCommutative (ChainSemigroup d n) := ⟨⟨mul_comm'⟩⟩

def code : ChainSemigroup d n → Option (Fin d × Fin n)
  | zero => none
  | mk k i => some (k, i)

theorem code_injective : Function.Injective (code : ChainSemigroup d n → _) := by
  intro a b h
  cases a <;> cases b <;> simp_all [code]

instance : Finite (ChainSemigroup d n) := Finite.of_injective _ code_injective

def len : ChainSemigroup d n → ℕ
  | zero => 0
  | mk _ i => i.val + 1

theorem len_mul {a b : ChainSemigroup d n} (h : a * b ≠ 0) : len (a * b) = len a + len b := by
  cases a with
  | zero => exact absurd (zero_mul' b) h
  | mk k i =>
    cases b with
    | zero => exact absurd (mul_zero' _) h
    | mk k' i' =>
      rw [mk_mul_mk] at h ⊢
      by_cases h1 : k = k' ∧ i.val + i'.val + 1 < n
      · rw [dite_eq_left h1]
        simp only [len]
        omega
      · rw [dite_eq_right h1] at h
        exact absurd rfl h

theorem len_le (a : ChainSemigroup d n) : len a ≤ n := by
  cases a with
  | zero => exact Nat.zero_le _
  | mk k i => exact i.2

theorem len_pos {a : ChainSemigroup d n} (h : a ≠ 0) : 1 ≤ len a := by
  cases a with
  | zero => exact absurd rfl h
  | mk k i => simp [len]

theorem productsVanish : ProductsVanish (fun x y : ChainSemigroup d n => x * y) (n + 1) := by
  refine ⟨by omega, fun xs z hlen => ?_⟩
  by_contra h
  have key : ∀ (ys : List (ChainSemigroup d n)), ys.foldr (fun x y => x * y) z ≠ 0 →
      ys.length + 1 ≤ len (ys.foldr (fun x y => x * y) z) := by
    intro ys
    induction ys with
    | nil => intro h'; simpa using len_pos h'
    | cons y ys ih =>
      intro h'
      simp only [List.foldr_cons, List.length_cons] at h' ⊢
      have hy : y ≠ 0 := by rintro rfl; exact h' (zero_mul _)
      have hw : ys.foldr (fun x y => x * y) z ≠ 0 := by
        intro h0; rw [h0] at h'; exact h' (mul_zero _)
      rw [len_mul h']
      have := len_pos hy
      have := ih hw
      omega
  have := key xs h
  have := len_le (xs.foldr (fun x y => x * y) z)
  omega

theorem mk_ne_zero (k : Fin d) (i : Fin n) : mk k i ≠ 0 := by
  intro h
  cases h

theorem mk_injective : Function.Injective fun p : Fin d × Fin n => mk p.1 p.2 := by
  intro p q h
  have h' : mk p.1 p.2 = mk q.1 q.2 := h
  injection h' with h1 h2
  exact Prod.ext h1 h2

theorem mk_mul_mk_other {k k' : Fin d} (h : k ≠ k') (i i' : Fin n) : mk k i * mk k' i' = 0 := by
  rw [mk_mul_mk, dite_eq_right (fun h' : k = k' ∧ i.val + i'.val + 1 < n => h h'.1)]
  rfl

theorem mk_zero_mul (k : Fin d) {i : ℕ} (hi : i + 1 < n) :
    mk k ⟨0, by omega⟩ * mk k ⟨i, by omega⟩ = mk k ⟨i + 1, hi⟩ := by
  rw [mk_mul_mk, dite_eq_left ⟨rfl, by simp only; omega⟩]
  exact congrArg (mk k) (Fin.ext (by simp only; omega))

theorem semigroupPower_mk (k : Fin d) (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    semigroupPower m (mk k ⟨0, hn⟩) = mk k ⟨m - 1, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · rfl
    · have e : semigroupPower (m + 1) (mk k ⟨0, hn⟩) =
          mk k ⟨0, hn⟩ * semigroupPower m (mk k ⟨0, hn⟩) := positivePower_succ _ hm' _
      rw [e, ih hm' (by omega)]
      have := mk_zero_mul k (n := n) (i := m - 1) (by omega)
      rw [this]
      exact congrArg (mk k) (Fin.ext (by simp only; omega))

end ChainSemigroup

end B0166
