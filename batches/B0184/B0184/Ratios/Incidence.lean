module

public import B0184.Ratios.Spectrum

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



variable {K : Type} [Field K] [Fintype K]

abbrev Plane (K : Type) := K × K

def incidence (b : K) (x y : Plane K) : ℝ :=
  if y.2 = x.1 * y.1 + x.2 + b then 1 else 0

theorem row_incidence (b : K) (x : Plane K) :
    ∑ y, incidence b x y = Fintype.card K := by
  rw [Fintype.sum_prod_type]
  simp [incidence]

theorem col_incidence (b : K) (y : Plane K) :
    ∑ x, incidence b x y = Fintype.card K := by
  rw [Fintype.sum_prod_type]
  have e : ∀ u v : K, incidence b (u, v) y = if v = y.2 - b - u * y.1 then 1 else 0 := by
    intro u v
    unfold incidence
    congr 1
    exact propext (by constructor <;> intro h <;> linear_combination -h)
  simp [e]

def kernel (b : K) (x y : Plane K) := incidence b x y - 1 / (Fintype.card K : ℝ)

theorem gram_incidence (b : K) (x z : Plane K) :
    ∑ y, incidence b x y * incidence b z y =
      if x.1 = z.1 then (if x.2 = z.2 then (Fintype.card K : ℝ) else 0) else 1 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ u : K, ∑ v, incidence b x (u, v) * incidence b z (u, v) =
      if (x.1 - z.1) * u = z.2 - x.2 then (1 : ℝ) else 0 := by
    intro u
    rw [Fintype.sum_eq_single (x.1 * u + x.2 + b)]
    · have h : x.1 * u + x.2 + b = z.1 * u + z.2 + b ↔ (x.1 - z.1) * u = z.2 - x.2 := by
        constructor <;> intro h <;> linear_combination h
      simp [incidence, h]
    · intro v hv
      simp [incidence, hv]
  simp_rw [e]
  by_cases hx : x.1 = z.1
  · simp [hx, eq_comm (a := (0 : K)), sub_eq_zero, eq_comm (a := z.2)]
  · have h : ∀ u : K, (x.1 - z.1) * u = z.2 - x.2 ↔ u = (z.2 - x.2) / (x.1 - z.1) := by
      intro u
      rw [eq_div_iff (sub_ne_zero.mpr hx), mul_comm]
    simp [h, hx]

theorem gram_kernel (b : K) (x z : Plane K) :
    ∑ y, kernel b x y * kernel b z y =
      (if x = z then (Fintype.card K : ℝ) else 0) - (if x.1 = z.1 then 1 else 0) := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∑ y, kernel b x y * kernel b z y =
      (∑ y, incidence b x y * incidence b z y) - 1 := by
    simp only [kernel, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul,
      row_incidence, sum_const, card_univ, Plane, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    field_simp
    ring
  rw [e, gram_incidence]
  by_cases h : x.1 = z.1 <;> simp [Prod.ext_iff, h]

theorem kernel_spectral (b : K) : SpectralBound (kernel b) (Fintype.card K : ℝ) := by
  apply spectral_of_quadratic
  intro f
  rw [gram_expansion]
  have h : ∀ i : Plane K,
      ∑ k, (∑ j, kernel b i j * kernel b k j) * f i * f k =
      (Fintype.card K : ℝ) * f i ^ 2 - f i * ∑ v, f (i.1, v) := by
    intro i
    simp only [gram_kernel, sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul]
    rw [sum_ite_eq, Fintype.sum_prod_type]
    simp [sq, mul_sum, mul_assoc]
    rw [sum_comm]
    simp
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum]
  apply sub_le_self
  rw [Fintype.sum_prod_type]
  apply sum_nonneg
  intro u _
  dsimp only
  rw [← sum_mul]
  exact mul_self_nonneg _

end Ratios

end B0184
