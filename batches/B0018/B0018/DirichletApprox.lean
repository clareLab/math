module

public import B0018.LatticeShear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {r s Q : ℕ}

def approxError (a b r s : ℕ) := (a:ℤ)*r - (b:ℤ)*s

def DirichletApprox (Q r s a b : ℕ) := |approxError a b r s| * Q ≤ (r:ℤ)

private theorem exists_dirichletApprox (pr : 0 < r) (pq : 0 < Q) (lt : r < s) :
    ∃ a b, 0 < a ∧ 0 < b ∧ b ≤ Q ∧ DirichletApprox Q r s a b := by
  let R (i : ℕ) := s*i % r
  let F (i : ℕ) := (R i * Q) / r
  have inside (i) (_ : i ∈ range (Q+1)) : F i ∈ range Q := by
    unfold F
    rw [mem_range, Nat.div_lt_iff_lt_mul pr, mul_comm Q]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ pr) pq
  obtain ⟨i, hi, j, hj, diff, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (range Q).card < (range (Q+1)).card by simp) inside
  wlog ord : i < j generalizing i j
  · exact this j hj i hi diff.symm eq.symm (by omega)
  have byDiv : s*i/r < s*j/r := by
    have le := Nat.mul_le_mul_left s ord
    have l := Nat.mul_div_le (s*i) r
    have up := Nat.mod_add_div (s*j) r
    have small := Nat.mod_lt (s*j) pr
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [Nat.mul_succ] at le
    omega
  let a := s*j/r - s*i/r
  let b := j-i
  have le : b ≤ Q := by have := mem_range.mp hj; unfold b; omega
  refine ⟨a, b, Nat.sub_pos_of_lt byDiv, Nat.sub_pos_of_lt ord, le, ?_⟩
  have de : approxError a b r s = (R i:ℤ) - R j := by
    have rel (k) : (R k:ℤ) + r * (↑(s*k/r):ℤ) = (s:ℤ)*k := by
      exact_mod_cast Nat.mod_add_div (s*k) r
    rw [approxError, show a = s*j/r - s*i/r from rfl, show b = j-i from rfl,
      Nat.cast_sub byDiv.le, Nat.cast_sub ord.le]
    linear_combination rel j - rel i
  have h (k) : R k * Q % r + r * F k = R k * Q := Nat.mod_add_div _ _
  have gap : |(R i:ℤ)*Q - (R j:ℤ)*Q| ≤ r := by
    have a1 := h i
    have a2 := h j
    rw [eq] at a1
    have := Nat.mod_lt (R i*Q) pr
    have := Nat.mod_lt (R j*Q) pr
    rw [abs_le]
    constructor <;> omega
  rw [DirichletApprox, de, ← Int.abs_natCast Q, ← abs_mul, sub_mul]
  exact gap

theorem exists_coprime_dirichletApprox (pr : 0 < r) (pq : 0 < Q) (lt : r < s) :
    ∃ a b, 0 < a ∧ 0 < b ∧ b ≤ Q ∧ a.Coprime b ∧ DirichletApprox Q r s a b := by
  obtain ⟨a, b, pa, pb, le, close⟩ := exists_dirichletApprox pr pq lt
  let g := a.gcd b
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ pa
  have da := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have db := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have x : 0 < a/g := Nat.div_pos (Nat.le_of_dvd pa (Nat.gcd_dvd_left a b)) pg
  have y : 0 < b/g := Nat.div_pos (Nat.le_of_dvd pb (Nat.gcd_dvd_right a b)) pg
  refine ⟨a/g, b/g, x, y, (Nat.div_le_self ..).trans le, Nat.coprime_div_gcd_div_gcd pg, ?_⟩
  have diff : approxError a b r s = (g:ℤ)*approxError (a/g) (b/g) r s := by
    have ea : (g:ℤ)*(↑(a/g):ℤ) = a := by exact_mod_cast da
    have eb : (g:ℤ)*(↑(b/g):ℤ) = b := by exact_mod_cast db
    unfold approxError
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ea, eb]
  rw [DirichletApprox, diff, abs_mul, Int.abs_natCast] at close
  have one : (1:ℤ) ≤ g := by omega
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) one) (Int.natCast_nonneg Q)) close

end B0018
