module

public import B0189.Haemers.Ordinary
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial

variable {ι κ : Type} [Fintype κ]

theorem haemersBound_le_of_coefficient {G : Graph} (h : ℕ)
    (A : Fin G.n → κ → ℂ[X]) (B : Fin G.n → κ → ℂ[X])
    (hd : ∀ i, (∑ j, A i j * B i j).coeff h = 1)
    (ho : ∀ i l, ¬ G.rel i l → (∑ j, A i j * B l j).coeff h = 0) :
    haemersBound G ≤ ((h : ℝ) + 1) * Fintype.card κ := by
  let S := Finset.antidiagonal h
  let U := fun i (a : S × κ) => (A i a.2).coeff a.1.val.1
  let V := fun i (a : S × κ) => (B i a.2).coeff a.1.val.2
  have he (i l) : ∑ a, U i a * V l a = (∑ j, A i j * B l j).coeff h := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_mul]
    exact Finset.sum_attach S (fun a => (A i j).coeff a.1 * (B l j).coeff a.2)
  have hc : Fintype.card (S × κ) = (h + 1) * Fintype.card κ := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.Nat.card_antidiagonal]
  have hle := haemersBound_le_of_matrices (G := G) U V (fun i => (he i i).trans (hd i))
    (fun i l hil => (he i l).trans (ho i l hil))
  simpa only [hc, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hle

theorem coeff_prod_eq {k : ℕ} (p q : Fin k → ℂ[X]) (h : ℕ)
    (hp : ∀ i, p i = X ^ h * q i) :
    (∏ i, p i).coeff (h * k) = ∏ i, (q i).coeff 0 := by
  have he : ∏ i, p i = X ^ (h * k) * ∏ i, q i := by
    simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_mul]
  rw [he, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  change constantCoeff (∏ i, q i) = ∏ i, constantCoeff (q i)
  rw [map_prod]

theorem coeff_prod_sum_mul {k : ℕ} (h : ℕ) (A B : Fin k → κ → ℂ[X]) (q : Fin k → ℂ[X])
    (hq : ∀ i, ∑ j, A i j * B i j = X ^ h * q i) :
    (∑ j : Fin k → κ, (∏ i, A i (j i)) * ∏ i, B i (j i)).coeff (h * k) =
      ∏ i, (q i).coeff 0 := by
  rw [← coeff_prod_eq (fun i => ∑ j, A i j * B i j) q h hq, Finset.prod_univ_sum,
    Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]

end B0189

end
