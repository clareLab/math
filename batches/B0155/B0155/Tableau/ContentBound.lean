module

public import B0155.Tableau.Count
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0155

open Finset

open Classical

noncomputable section

variable {k : ℕ}

def transpositionEigenvalue (w : Fin k → ℕ) : ℝ :=
  (∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : ℝ) else 0) - ∑ m, (content w m : ℝ)

theorem two_mul_pairs (k : ℕ) :
    2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : ℤ) else 0) = k * ((k : ℤ) - 1) := by
  rw [Finset.sum_comm]
  have h : ∀ b : Fin k, (∑ a : Fin k, if a < b then (1 : ℤ) else 0) = b.val := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun a : Fin k => a < b) = Finset.Iio b := by
      ext a
      simp
    rw [this, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) k]
  have h2 := Finset.sum_range_id_mul_two k
  have h3 : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = (k * (k - 1) : ℕ) := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  · push_cast at h3
    rw [Nat.cast_sub (by omega)] at h3
    push_cast at h3
    linarith

theorem two_mul_sum_prefixCount (w : Fin k → ℕ) (r : ℕ) :
    ∀ M, 2 * (∑ m : Fin k, if m.val < M ∧ w m = r then (prefixCount w r m : ℤ) else 0) =
      (prefixCount w r M : ℤ) * ((prefixCount w r M : ℤ) - 1) := by
  intro M
  induction M with
  | zero => simp [prefixCount_zero]
  | succ M ih =>
    by_cases hM : M < k
    · have hs := prefixCount_succ w r ⟨M, hM⟩
      simp only at hs
      have hsplit : ∀ m : Fin k, (if m.val < M + 1 ∧ w m = r then (prefixCount w r m : ℤ) else 0) =
          (if m.val < M ∧ w m = r then (prefixCount w r m : ℤ) else 0) +
          (if m = ⟨M, hM⟩ ∧ w m = r then (prefixCount w r m : ℤ) else 0) := by
        intro m
        by_cases h1 : m = ⟨M, hM⟩
        · subst h1
          simp
        · have h2 : m.val ≠ M := fun h => h1 (Fin.ext h)
          by_cases h3 : m.val < M
          · have h4 : m.val < M + 1 := by omega
            simp [h1, h3, h4]
          · have h4 : ¬ m.val < M + 1 := by omega
            simp [h1, h3, h4]
      rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_add_distrib, mul_add, ih, hs]
      rw [Finset.sum_eq_single (⟨M, hM⟩ : Fin k) (fun m _ hm => by simp [hm]) (by simp)]
      by_cases hw : w ⟨M, hM⟩ = r
      · simp only [hw, ite_true, and_self]
        push_cast
        ring
      · simp only [hw, ite_false, and_false, add_zero]
        ring
    · have he : ∀ m : Fin k, (m.val < M + 1 ∧ w m = r) ↔ (m.val < M ∧ w m = r) := by
        intro m
        have := m.isLt
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      simp only [he]
      rw [ih, prefixCount_succ_of_le w r (by omega)]

theorem sum_shape (w : Fin k → ℕ) (hw : IsYamanouchi w) :
    ∑ r ∈ range k, shape w r = k := by
  unfold shape prefixCount
  rw [Finset.sum_comm]
  have h : ∀ m : Fin k, (∑ r ∈ range k, if m.val < k ∧ w m = r then 1 else 0) = 1 := by
    intro m
    have hm : w m < k := by have := le_of_isYamanouchi hw m; have := m.isLt; omega
    rw [Finset.sum_eq_single (w m)]
    · simp [m.isLt]
    · intro r _ hr
      simp [Ne.symm hr]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  rw [Finset.sum_congr rfl fun m _ => h m]
  simp

theorem two_mul_sum_column_le (w : Fin k → ℕ) (hw : IsYamanouchi w) :
    2 * ∑ m, (column w m : ℤ) ≤ k * ((shape w 0 : ℤ) - 1) := by
  have h1 : ∀ m : Fin k, (column w m : ℤ) =
      ∑ r ∈ range k, if m.val < k ∧ w m = r then (prefixCount w r m : ℤ) else 0 := by
    intro m
    have hm : w m < k := by have := le_of_isYamanouchi hw m; have := m.isLt; omega
    rw [Finset.sum_eq_single (w m)]
    · simp [column, m.isLt]
    · intro r _ hr
      simp [Ne.symm hr]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  have h2 : ∀ r ∈ range k, 2 * (∑ m : Fin k, if m.val < k ∧ w m = r then
      (prefixCount w r m : ℤ) else 0) ≤ (shape w r : ℤ) * ((shape w 0 : ℤ) - 1) := by
    intro r _
    rw [two_mul_sum_prefixCount w r k]
    have h3 : shape w r ≤ shape w 0 := shape_antitone hw (Nat.zero_le r)
    have h3' : (shape w r : ℤ) ≤ shape w 0 := by exact_mod_cast h3
    have h4 : (0 : ℤ) ≤ shape w r := by positivity
    unfold shape at h3' h4 ⊢
    nlinarith
  calc _ ≤ ∑ r ∈ range k, (shape w r : ℤ) * ((shape w 0 : ℤ) - 1) := Finset.sum_le_sum h2
    _ = (∑ r ∈ range k, (shape w r : ℤ)) * ((shape w 0 : ℤ) - 1) := by rw [Finset.sum_mul]
    _ = k * ((shape w 0 : ℤ) - 1) := by
        rw [← Nat.cast_sum, sum_shape w hw]

theorem sum_letters_ge (w : Fin k → ℕ) :
    (k : ℤ) - shape w 0 ≤ ∑ m, (w m : ℤ) := by
  have h : (shape w 0 : ℤ) = ∑ m : Fin k, if w m = 0 then (1 : ℤ) else 0 := by
    unfold shape prefixCount
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [m.isLt]
  rw [h]
  have hk : (k : ℤ) = ∑ m : Fin k, (1 : ℤ) := by simp
  rw [hk, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with h0
  · simp [h0]
  · have : 1 ≤ w m := Nat.one_le_iff_ne_zero.2 h0
    have : (1 : ℤ) ≤ w m := by exact_mod_cast this
    linarith

theorem eigenvalue_ge (w : Fin k → ℕ) (hw : IsYamanouchi w) :
    (k : ℝ) * ((k : ℝ) - shape w 0) / 2 ≤ transpositionEigenvalue w := by
  have h1 := two_mul_pairs k
  have h2 := two_mul_sum_column_le w hw
  have h3 := sum_letters_ge w
  have h4 : shape w 0 ≤ k := by
    have := sum_shape w hw
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      unfold shape prefixCount
      simp
    · calc shape w 0 ≤ ∑ r ∈ range k, shape w r :=
          Finset.single_le_sum (fun r _ => Nat.zero_le _) (Finset.mem_range.2 hk)
        _ = k := this
  have hc : ∑ m, (content w m : ℤ) = ∑ m, (column w m : ℤ) - ∑ m, (w m : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    rfl
  have key : (k : ℤ) * ((k : ℤ) - shape w 0) ≤
      2 * ((∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : ℤ) else 0) - ∑ m, content w m) := by
    rw [hc]
    have h4' : (shape w 0 : ℤ) ≤ k := by exact_mod_cast h4
    nlinarith
  unfold transpositionEigenvalue
  have key' : ((k : ℤ) * ((k : ℤ) - shape w 0) : ℝ) ≤
      ((2 * ((∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : ℤ) else 0) -
        ∑ m, content w m) : ℤ) : ℝ) := by exact_mod_cast key
  push_cast at key'
  have e : (∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : ℝ) else 0) =
      ((∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [e]
  push_cast
  linarith

end

end B0155
