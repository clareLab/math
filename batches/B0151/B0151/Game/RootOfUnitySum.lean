module

public import B0040.Analysis.Operator
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

namespace B0151

open B0040

theorem ω_pow_mod {m : ℕ} (hm : 0 < m) (n : ℕ) : ω m ^ (n % m) = ω m ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, (ω_prim hm).pow_eq_one, one_pow,
    mul_one]

section RootOfUnitySum

variable {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}

noncomputable def rootOfUnitySum (m : ℕ) (Q : Fin m → A) : A := ∑ a : Fin m, ω m ^ (a : ℕ) • Q a

theorem rootOfUnitySum_pow {Q : Fin m → A} (horth : ∀ a b, Q a * Q b = if a = b then Q a else 0)
    (hsum : ∑ a, Q a = 1) (k : ℕ) :
    rootOfUnitySum m Q ^ k = ∑ a : Fin m, ω m ^ ((a : ℕ) * k) • Q a := by
  induction k with
  | zero => simp [hsum]
  | succ k ih =>
    rw [pow_succ, ih, rootOfUnitySum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [smul_mul_smul_comm, horth, ite_eq_left rfl, ← pow_add, mul_add, mul_one]
    · intro b _ hb
      rw [smul_mul_smul_comm, horth, ite_eq_right (Ne.symm hb), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h

theorem rootOfUnitySum_pow_self (hm : 0 < m) {Q : Fin m → A}
    (horth : ∀ a b, Q a * Q b = if a = b then Q a else 0) (hsum : ∑ a, Q a = 1) :
    rootOfUnitySum m Q ^ m = 1 := by
  rw [rootOfUnitySum_pow horth hsum]
  simp only [pow_mul', (ω_prim hm).pow_eq_one, one_pow, one_smul, hsum]

theorem commute_rootOfUnitySum {Q Q' : Fin m → A} (h : ∀ a b, Commute (Q a) (Q' b)) :
    Commute (rootOfUnitySum m Q) (rootOfUnitySum m Q') :=
  Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    ((h a b).smul_left _).smul_right _

theorem rootOfUnitySum_eq_one {Q : Fin m → A} (hsum : ∑ a, Q a = 1)
    (hQ : ∀ a : Fin m, (a : ℕ) ≠ 0 → Q a = 0) : rootOfUnitySum m Q = 1 := by
  rw [← hsum, rootOfUnitySum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (a : ℕ) = 0
  · rw [ha, pow_zero, one_smul]
  · rw [hQ a ha, smul_zero]

theorem rootOfUnitySum_mul_mul (hm : 0 < m) {Q₀ Q₁ Q₂ : Fin m → A} (h₀ : ∑ a, Q₀ a = 1)
    (h₁ : ∑ a, Q₁ a = 1) (h₂ : ∑ a, Q₂ a = 1) (b : Fin m)
    (h : ∀ a₀ a₁ a₂ : Fin m, ((a₀ : ℕ) + a₁ + a₂) % m ≠ b → Q₀ a₀ * Q₁ a₁ * Q₂ a₂ = 0) :
    rootOfUnitySum m Q₀ * rootOfUnitySum m Q₁ * rootOfUnitySum m Q₂ = ω m ^ (b : ℕ) • 1 := by
  have key : ∀ a₀ a₁ a₂ : Fin m,
      ω m ^ (a₀ : ℕ) • Q₀ a₀ * ω m ^ (a₁ : ℕ) • Q₁ a₁ * ω m ^ (a₂ : ℕ) • Q₂ a₂ =
        ω m ^ (b : ℕ) • (Q₀ a₀ * Q₁ a₁ * Q₂ a₂) := by
    intro a₀ a₁ a₂
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add]
    by_cases hs : ((a₀ : ℕ) + a₁ + a₂) % m = b
    · rw [← ω_pow_mod hm, hs]
    · rw [h a₀ a₁ a₂ hs, smul_zero, smul_zero]
  have e : rootOfUnitySum m Q₀ * rootOfUnitySum m Q₁ * rootOfUnitySum m Q₂ =
      ω m ^ (b : ℕ) • ((∑ a, Q₀ a) * (∑ a, Q₁ a) * (∑ a, Q₂ a)) := by
    simp only [rootOfUnitySum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, key]
  rw [e, h₀, h₁, h₂, one_mul, one_mul]

end RootOfUnitySum

end B0151
