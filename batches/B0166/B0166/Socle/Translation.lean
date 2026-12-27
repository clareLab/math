module

public import B0166.Socle.MixedProducts

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

local notation "𝓤" => Unitization F (ProductRing μ hμ)
local notation "ι" => toUnitization μ hμ

theorem IsSoc.sum {κ : Type*} (s : Finset κ) (f : κ → 𝓤) (h : ∀ i ∈ s, IsSoc μ hμ (f i)) :
    IsSoc μ hμ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSoc_zero (μ := μ) (hμ := hμ)
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

variable [Infinite F] [FiniteDimensional F A] {n : ℕ}
  (hnF : ∀ i : ℕ, 1 ≤ i → i < n → (i : F) ≠ 0)

include hnF

theorem isSoc_power_mul {u : A} (hu : u ∈ maxRankSet (socleMap μ hμ (n - 1))) {z : A}
    (hz : IsSoc μ hμ (ι u ^ (n - 1) * ι z)) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsSoc μ hμ (ι u ^ (n - m) * ι z ^ m) := by
  have := isSoc_mixed μ hμ (j := n - 1) (fun i h1 h2 => hnF i h1 (by omega)) (m - 1)
    (by omega) u hu z z hz hz
  refine this.congr μ hμ ?_
  rw [show n - 1 - (m - 1) = n - m by omega, mul_assoc, ← pow_succ, Nat.sub_add_cancel hm1]

theorem mul_power_eq_zero (hn : 3 ≤ n) {u : A} (hu : u ∈ maxRankSet (socleMap μ hμ (n - 2)))
    {z : A} (hz : mulMap μ hμ (ι u ^ (n - 2)) z = 0) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ι u ^ (n - m) * ι z ^ m = 0 := by
  have hz' : IsSoc μ hμ (ι u ^ (n - 2) * ι z) := by
    rw [← toUnitization_mulMap, hz, toUnitization_zero]
    exact isSoc_zero
  have hmix := isSoc_mixed μ hμ (j := n - 2) (fun i h1 h2 => hnF i h1 (by omega))
  rcases Nat.lt_or_ge m n with hlt | hge
  · have := hmix (m - 1) (by omega) u hu z z hz' hz' u
    calc ι u ^ (n - m) * ι z ^ m =
        ι u ^ (n - 2 - (m - 1)) * ι z ^ (m - 1) * ι z * ι u := by
          rw [show n - m = n - 2 - (m - 1) + 1 by omega, pow_succ,
            show ι z ^ m = ι z ^ (m - 1) * ι z by rw [← pow_succ, Nat.sub_add_cancel hm1]]
          ring
      _ = 0 := this
  · have hm : m = n := le_antisymm hmn hge
    subst hm
    have := hmix (m - 2) (by omega) u hu z z hz' hz' z
    calc ι u ^ (m - m) * ι z ^ m = ι u ^ (m - 2 - (m - 2)) * ι z ^ (m - 2) * ι z * ι z := by
          rw [Nat.sub_self, Nat.sub_self, pow_zero, one_mul, one_mul, mul_assoc, ← pow_two,
            ← pow_add, show m - 2 + 2 = m by omega]
      _ = 0 := this

theorem power_translate_kernel (hn : 2 ≤ n) {u : A}
    (hu : u ∈ maxRankSet (socleMap μ hμ (n - 2))) {z : A}
    (hz : mulMap μ hμ (ι u ^ (n - 2)) z = 0) (y : A) :
    (ι u * ι y + ι z) ^ n = ι u ^ n * ι y ^ n := by
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · have hn2 : n = 2 := by omega
    subst hn2
    rw [Nat.sub_self, pow_zero, mulMap_one] at hz
    rw [hz, toUnitization_zero, add_zero, mul_pow]
  rw [add_comm, add_pow, Finset.sum_eq_single 0]
  · simp [mul_pow]
  · intro m hm hm0
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have h0 := mul_power_eq_zero μ hμ hnF hge hu hz (Nat.one_le_iff_ne_zero.mpr hm0) hmn
    calc ι z ^ m * (ι u * ι y) ^ (n - m) * (n.choose m : 𝓤) =
        (ι u ^ (n - m) * ι z ^ m) * ι y ^ (n - m) * (n.choose m : 𝓤) := by ring
      _ = 0 := by rw [h0, zero_mul, zero_mul]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem power_translate_socle (hn : 2 ≤ n) {u : A}
    (hu : u ∈ maxRankSet (socleMap μ hμ (n - 1))) {z : A}
    (hz : IsSoc μ hμ (ι u ^ (n - 1) * ι z)) (y : A) :
    (ι u * ι y + ι z) ^ n = ι u ^ n * ι y ^ n + ι z ^ n := by
  rw [add_comm, add_pow, Finset.sum_eq_add_of_mem 0 n (by simp) (by simp) (by omega)]
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self, mul_pow]
  · intro m hm hmm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hs := isSoc_power_mul μ hμ hnF hu hz (Nat.one_le_iff_ne_zero.mpr hmm.1) hmn
    have hy : ι y ^ (n - m) = ι (power μ (n - m) y) := toUnitization_pow μ hμ (by omega) y
    calc ι z ^ m * (ι u * ι y) ^ (n - m) * (n.choose m : 𝓤) =
        (ι u ^ (n - m) * ι z ^ m) * ι y ^ (n - m) * (n.choose m : 𝓤) := by ring
      _ = 0 := by rw [hy, hs, zero_mul]

theorem isSoc_power_socle {u : A} (hn : 1 ≤ n) (hu : u ∈ maxRankSet (socleMap μ hμ (n - 1)))
    {z : A} (hz : IsSoc μ hμ (ι u ^ (n - 1) * ι z)) : IsSoc μ hμ (ι z ^ n) := by
  have := isSoc_power_mul μ hμ hnF hu hz hn le_rfl
  rwa [Nat.sub_self, pow_zero, one_mul] at this

theorem translate_power_mul {u : A} (hu : u ∈ maxRankSet (socleMap μ hμ (n - 1))) {z : A}
    (hz : IsSoc μ hμ (ι u ^ (n - 1) * ι z)) (a : A) :
    (ι u + ι z) ^ n * ι a = ι u ^ n * ι a := by
  rw [add_comm, add_pow, Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hs := isSoc_power_mul μ hμ hnF hu hz (Nat.one_le_iff_ne_zero.mpr hm0) hmn
    calc ι z ^ m * ι u ^ (n - m) * (n.choose m : 𝓤) * ι a =
        (ι u ^ (n - m) * ι z ^ m) * ι a * (n.choose m : 𝓤) := by ring
      _ = 0 := by rw [hs, zero_mul]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem isSoc_translate {u : A} (hu : u ∈ maxRankSet (socleMap μ hμ (n - 1))) {z : A}
    (hz : IsSoc μ hμ (ι u ^ (n - 1) * ι z)) {h : A} (hh : IsSoc μ hμ (ι u ^ (n - 1) * ι h)) :
    IsSoc μ hμ ((ι u + ι z) ^ (n - 1) * ι h) := by
  rw [add_comm, add_pow, Finset.sum_mul]
  refine IsSoc.sum μ hμ _ _ fun m hm => ?_
  have hmn : m ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have := isSoc_mixed μ hμ (j := n - 1) (fun i h1 h2 => hnF i h1 (by omega)) m hmn u hu z h hz hh
  have h2 := this.mul_right ((n - 1).choose m : 𝓤)
  exact h2.congr μ hμ (by ring)

end B0166
