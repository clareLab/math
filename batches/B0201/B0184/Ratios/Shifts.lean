module

public import B0184.Ratios.Incidence

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



variable {K : Type} [Field K] [Fintype K] (L : Finset K)

def shifts (x y : Plane K) := ∑ b ∈ L, incidence b x y

omit [Fintype K] in
theorem shifts_zero_one (x y : Plane K) : shifts L x y = 0 ∨ shifts L x y = 1 := by
  let c := y.2 - (x.1 * y.1 + x.2)
  have he : ∀ b : K, incidence b x y = if c = b then (1 : ℝ) else 0 := by
    intro b
    simp [c, incidence, sub_eq_iff_eq_add', add_comm]
  unfold shifts
  simp_rw [he]
  rw [sum_ite_eq]
  split <;> simp

theorem row_shifts (x : Plane K) :
    ∑ y, shifts L x y = (L.card : ℝ) * Fintype.card K := by
  unfold shifts
  rw [sum_comm]
  simp [row_incidence]

theorem col_shifts (y : Plane K) :
    ∑ x, shifts L x y = (L.card : ℝ) * Fintype.card K := by
  unfold shifts
  rw [sum_comm]
  simp [col_incidence]

theorem shifts_hypercontractive (hL : L.card = 8) :
    Hypercontractive (regularLaw (shifts L) (L.card * (Fintype.card K : ℝ))) := by
  let n : ℝ := Fintype.card K
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hl : (L.card : ℝ) ≤ n := by unfold n; exact_mod_cast L.card_le_univ
  have he : (L.card : ℝ) * n / Fintype.card (Plane K) = (L.card : ℝ) / n := by
    rw [Fintype.card_prod, Nat.cast_mul]
    change (L.card : ℝ) * n / (n * n) = _
    field_simp
  have hc : centered (shifts L) ((L.card : ℝ) * n) =
      fun x y => ∑ b ∈ L, kernel b x y := by
    funext x y
    rw [centered, he]
    simp [kernel, shifts, sum_sub_distrib, n, div_eq_mul_inv]
  refine regular_hypercontractive (row_shifts L) (col_shifts L)
    (s := (L.card : ℝ) ^ 2 * n) ?_ (by positivity) ?_ ?_ ?_
  · rw [hL]; positivity
  · rw [Fintype.card_prod, Nat.cast_mul, hL]
    unfold n
    exact le_of_eq (by push_cast; ring)
  · intro i j
    rw [centered, he]
    have h1 := (div_le_one hn).mpr hl
    have h0 : 0 ≤ (L.card : ℝ) / n := by positivity
    rcases shifts_zero_one L i j with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  · rw [hc]
    exact spectral_sum L kernel kernel_spectral

end Ratios

end B0184
