module

public import B0166.Examples.PowerSpaces
public import B0166.Socle.Multiplication

@[expose] public section

noncomputable section

namespace B0166

open Module Finset ChainSemigroup

variable {F : Type} [Field F] {n : ℕ}

theorem chain_productsVanish :
    ProductsVanish (binaryProduct (contractedProduct F (ChainSemigroup 3 (n + 1)))) (n + 2) :=
  contracted_productsVanish ChainSemigroup.productsVanish

local notation "μ₀" => contractedProduct F (ChainSemigroup 3 (n + 1))
local notation "hμ₀" => (contractedProduct_commAssoc (K := F) (S := ChainSemigroup 3 (n + 1)))
local notation "𝓤" => Unitization F (ProductRing μ₀ hμ₀)
local notation "ι" => toUnitization μ₀ hμ₀

theorem chainVec_eq_pow (k : Fin 3) (j : ℕ) (hj : j ≤ n) :
    ι (chainVec n k ⟨j, by omega⟩) = ι (chainVec n k ⟨0, by omega⟩) ^ (j + 1) := by
  rw [toUnitization_pow μ₀ hμ₀ (by omega), chainVec, chainVec, ← contractedOf_power,
    semigroupPower_mk k (by omega) (by omega) (by omega)]
  rfl

theorem pow_chainVec_eq_zero (k : Fin 3) {m : ℕ} (hm : n + 2 ≤ m) :
    ι (chainVec n k ⟨0, by omega⟩) ^ m = 0 := by
  rw [toUnitization_pow μ₀ hμ₀ (by omega),
    power_eq_zero_of_productsVanish μ₀ chain_productsVanish hm, toUnitization_zero]

theorem chainVec_mul_other {k k' : Fin 3} (h : k ≠ k') :
    ι (chainVec n k ⟨0, by omega⟩) * ι (chainVec n k' ⟨0, by omega⟩) = 0 := by
  rw [← toUnitization_mul, chainVec_mul, dite_eq_right (fun h' => h h'.1), toUnitization_zero]

omit [Field F] in
theorem chain_term_pow {K R : Type*} [Field K] [CommRing R] [Algebra K R] (hn : 1 ≤ n) (s : R)
    (hs : ∀ m, n + 2 ≤ m → s ^ m = 0) (a b : K) :
    (s * (algebraMap K R a + b • s)) ^ n =
      a ^ n • s ^ n + ((n : K) * a ^ (n - 1) * b) • s ^ (n + 1) := by
  rw [mul_pow, add_comm (algebraMap K R a), add_pow, mul_sum]
  rw [Finset.sum_eq_add_of_mem 0 1 (by simp) (by simp; omega) (by omega)]
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, Algebra.smul_def, map_mul, map_pow, map_natCast]
    ring
  · intro i hi hii
    have hi2 : 2 ≤ i := by omega
    have e : s ^ n * ((b • s) ^ i * (algebraMap K R a) ^ (n - i) * (n.choose i : R)) =
        s ^ (n + i) * ((algebraMap K R b) ^ i * (algebraMap K R a) ^ (n - i) *
          (n.choose i : R)) := by
      rw [Algebra.smul_def]
      ring
    rw [e, hs _ (by omega), zero_mul]

theorem chain_power (hn : 2 ≤ n) (v w : Fin 3 → F) :
    power μ₀ n (∑ k, (v k • chainVec n k ⟨0, by omega⟩ + w k • chainVec n k ⟨1, by omega⟩)) =
      ∑ k, (v k ^ n • chainVec n k ⟨n - 1, by omega⟩ +
        ((n : F) * v k ^ (n - 1) * w k) • chainVec n k ⟨n, by omega⟩) := by
  apply toUnitization_injective μ₀ hμ₀
  rw [← toUnitization_pow μ₀ hμ₀ (by omega)]
  let s : Fin 3 → 𝓤 := fun k => ι (chainVec n k ⟨0, by omega⟩)
  have hs : ∀ k m, n + 2 ≤ m → s k ^ m = 0 := fun k m hm => pow_chainVec_eq_zero k hm
  have hterm : ∀ k, ι (v k • chainVec n k ⟨0, by omega⟩ + w k • chainVec n k ⟨1, by omega⟩) =
      s k * (algebraMap F 𝓤 (v k) + w k • s k) := by
    intro k
    rw [toUnitization_add, toUnitization_smul, toUnitization_smul, chainVec_eq_pow k 1 (by omega)]
    simp only [s, Algebra.smul_def]
    ring
  have hrhs : ∀ k, ι (v k ^ n • chainVec n k ⟨n - 1, by omega⟩ +
      ((n : F) * v k ^ (n - 1) * w k) • chainVec n k ⟨n, by omega⟩) =
        v k ^ n • s k ^ n + ((n : F) * v k ^ (n - 1) * w k) • s k ^ (n + 1) := by
    intro k
    rw [toUnitization_add, toUnitization_smul, toUnitization_smul,
      chainVec_eq_pow k (n - 1) (by omega), chainVec_eq_pow k n le_rfl, Nat.sub_add_cancel
        (by omega : 1 ≤ n)]
  rw [toUnitization_sum, toUnitization_sum, sum_congr rfl fun k _ => hterm k,
    sum_congr rfl fun k _ => hrhs k, Fin.sum_univ_three, Fin.sum_univ_three]
  have h01 : s 0 * (algebraMap F 𝓤 (v 0) + w 0 • s 0) *
      (s 1 * (algebraMap F 𝓤 (v 1) + w 1 • s 1)) = 0 := by
    have := chainVec_mul_other (F := F) (n := n) (k := 0) (k' := 1) (by decide)
    calc _ = (s 0 * s 1) * ((algebraMap F 𝓤 (v 0) + w 0 • s 0) *
          (algebraMap F 𝓤 (v 1) + w 1 • s 1)) := by ring
      _ = 0 := by rw [show s 0 * s 1 = 0 from this, zero_mul]
  have h012 : (s 0 * (algebraMap F 𝓤 (v 0) + w 0 • s 0) +
      s 1 * (algebraMap F 𝓤 (v 1) + w 1 • s 1)) *
        (s 2 * (algebraMap F 𝓤 (v 2) + w 2 • s 2)) = 0 := by
    have h02 := chainVec_mul_other (F := F) (n := n) (k := 0) (k' := 2) (by decide)
    have h12 := chainVec_mul_other (F := F) (n := n) (k := 1) (k' := 2) (by decide)
    calc _ = (s 0 * s 2) * ((algebraMap F 𝓤 (v 0) + w 0 • s 0) *
          (algebraMap F 𝓤 (v 2) + w 2 • s 2)) + (s 1 * s 2) *
            ((algebraMap F 𝓤 (v 1) + w 1 • s 1) * (algebraMap F 𝓤 (v 2) + w 2 • s 2)) := by ring
      _ = 0 := by rw [show s 0 * s 2 = 0 from h02, show s 1 * s 2 = 0 from h12]; ring
  rw [pow_add_of_mul_eq_zero h012 (by omega), pow_add_of_mul_eq_zero h01 (by omega),
    chain_term_pow (by omega) _ (hs 0), chain_term_pow (by omega) _ (hs 1),
    chain_term_pow (by omega) _ (hs 2)]

end B0166
