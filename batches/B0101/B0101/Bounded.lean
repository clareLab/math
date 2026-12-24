module

public import B0101.BoundedCount
public import B0101.Correction

@[expose] public section

namespace B0101

open Finset Filter Real

theorem modEq_lcm_of_modEq {n m a b : ℕ} (h1 : a ≡ b [MOD n]) (h2 : a ≡ b [MOD m]) :
    a ≡ b [MOD Nat.lcm n m] := by
  rw [Nat.modEq_iff_dvd, Int.ofNat_dvd_left] at h1 h2 ⊢
  exact Nat.lcm_dvd h1 h2

theorem exists_modEq_lcm_iff {m q y z : ℕ} (h : y ≡ z [MOD Nat.gcd m q]) :
    ∃ t, ∀ x, (x ≡ y [MOD m] ∧ x ≡ z [MOD q]) ↔ x ≡ t [MOD Nat.lcm m q] := by
  obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder' h
  refine ⟨t, fun x => ⟨fun hx => modEq_lcm_of_modEq (hx.1.trans ht1.symm) (hx.2.trans ht2.symm),
    fun hx => ⟨?_, ?_⟩⟩⟩
  · exact (Nat.ModEq.of_dvd (Nat.dvd_lcm_left m q) hx).trans ht1
  · exact (Nat.ModEq.of_dvd (Nat.dvd_lcm_right m q) hx).trans ht2

theorem sieveFactor_filter_mul (D : ℕ → Finset ℕ) (S : Finset ℕ) (ℓ : ℕ) :
    sieveFactor D {p ∈ S | p ∣ ℓ} * sieveFactor D {p ∈ S | ¬ p ∣ ℓ} = sieveFactor D S := by
  rw [sieveFactor, sieveFactor, sieveFactor, prod_filter_mul_prod_filter_not]

theorem sieveFactor_mul_lcm_gcd (D : ℕ → Finset ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (m q : ℕ) :
    sieveFactor D {p ∈ S | p ∣ m} * sieveFactor D {p ∈ S | p ∣ q} =
      sieveFactor D {p ∈ S | p ∣ Nat.lcm m q} * sieveFactor D {p ∈ S | p ∣ Nat.gcd m q} := by
  simp only [sieveFactor, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpp := hS p hp
  have hl : p ∣ Nat.lcm m q ↔ p ∣ m ∨ p ∣ q := by
    constructor
    · intro h
      exact (Nat.Prime.dvd_mul hpp).1 (h.trans (Nat.lcm_dvd_mul m q))
    · rintro (h | h)
      · exact h.trans (Nat.dvd_lcm_left m q)
      · exact h.trans (Nat.dvd_lcm_right m q)
  have hg : p ∣ Nat.gcd m q ↔ p ∣ m ∧ p ∣ q := Nat.dvd_gcd_iff
  by_cases h1 : p ∣ m <;> by_cases h2 : p ∣ q <;> simp [h1, h2, hl, hg]

theorem sum_subtype_filter (L : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (F : {x // x ∈ L} → ℝ) :
    ∑ k ∈ (univ : Finset {x // x ∈ L}) with P k.1, F k =
      ∑ x ∈ L with P x, (if hx : x ∈ L then F ⟨x, hx⟩ else 0) := by
  rw [sum_filter, sum_filter, ← sum_coe_sort L]
  refine sum_congr rfl fun k _ => ?_
  rw [dite_eq_left k.2]

theorem sieveFactor_nonneg_le_one {D : ℕ → Finset ℕ} {T : Finset ℕ}
    (h : ∀ p ∈ T, 0 < p ∧ #(D p) ≤ p) : 0 ≤ sieveFactor D T ∧ sieveFactor D T ≤ 1 := by
  have hf : ∀ p ∈ T, 0 ≤ 1 - (#(D p) : ℝ) / p ∧ 1 - (#(D p) : ℝ) / p ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (h p hp).1
    have hD : (#(D p) : ℝ) ≤ p := by exact_mod_cast (h p hp).2
    constructor
    · rw [sub_nonneg, div_le_one hp0]
      exact hD
    · have : 0 ≤ (#(D p) : ℝ) / p := by positivity
      linarith
  exact ⟨prod_nonneg fun p hp => (hf p hp).1, prod_le_one_of_le_one (fun p hp => (hf p hp).1)
    (fun p hp => (hf p hp).2)⟩

theorem sum_subtype_filter_val (L : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    ∑ k ∈ (univ : Finset {x // x ∈ L}) with P k.1, g k.1 = ∑ x ∈ L with P x, g x := by
  rw [sum_filter, sum_filter]
  exact sum_coe_sort L (fun x => if P x then g x else 0)

theorem count_admissible {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 1 ≤ d) {B : ℕ}
    (hB : 16 ≤ B ∧
      64 * exp 144 * ((2 * d * (Nat.log 2 B + 1) : ℕ) : ℝ) ^ 128 ≤
        a * 2 ^ (24 * Nat.log 2 B + 27) ∧
      32 * ((10 * (Nat.log 2 B + 1) + 2 : ℕ) : ℝ) ≤ a * 2 ^ (10 * (Nat.log 2 B + 1)))
    (S : Finset ℕ) (D C : ℕ → Finset ℕ) (hS : SieveConditions B S D)
    (hC : ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), C p ⊆ range p ∧ #(C p) ≤ 4)
    {n N ℓ : ℕ} (r : ℕ) (hN : B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ B ^ 2) (hadm : ∀ p ∈ S, p ∣ ℓ → r % p ∉ D p) :
    |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
        ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∉ C p} : ℝ) -
      N / ℓ * (sieveFactor D {p ∈ S | ¬ p ∣ ℓ} * sieveFactor C (primesIoc (B ^ 2) (B ^ (2 * d))))|
      ≤ a / (64 * B ^ 2) * (N / ℓ) * sieveFactor D {p ∈ S | ¬ p ∣ ℓ} := by
  have hest := sieve_count_estimate (n := n) ha hd hB S D C hS hC r hN hℓ1 hℓ
  have hBdS : ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), p ∉ S := by
    intro p hp hpS
    have h1 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have h2 := (hS p hpS).2.1
    have : B < B ^ 2 := by nlinarith [hB.1]
    omega
  have hset : {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ (∀ p ∈ S, x % p ∉ D p) ∧
      ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∉ C p} =
      {x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧
        ∀ p ∈ {p ∈ S | ¬ p ∣ ℓ} ∪ primesIoc (B ^ 2) (B ^ (2 * d)),
          x % p ∉ (if p ∈ {p ∈ S | ¬ p ∣ ℓ} then D p else C p)} := by
    refine filter_congr fun x _ => ?_
    constructor
    · rintro ⟨hr, hS1, hC1⟩
      refine ⟨hr, fun p hp => ?_⟩
      rcases mem_union.1 hp with h | h
      · rw [ite_eq_left h]
        exact hS1 p (mem_filter.1 h).1
      · have : p ∉ {p ∈ S | ¬ p ∣ ℓ} := fun h' => hBdS p h (mem_filter.1 h').1
        rw [ite_eq_right this]
        exact hC1 p h
    · rintro ⟨hr, hall⟩
      refine ⟨hr, fun p hp => ?_, fun p hp => ?_⟩
      · by_cases hpl : p ∣ ℓ
        · have : x % p = r % p := Nat.ModEq.of_dvd hpl hr
          rw [this]
          exact hadm p hp hpl
        · have hmem : p ∈ {p ∈ S | ¬ p ∣ ℓ} := mem_filter.2 ⟨hp, hpl⟩
          have := hall p (mem_union_left _ hmem)
          rwa [ite_eq_left hmem] at this
      · have : p ∉ {p ∈ S | ¬ p ∣ ℓ} := fun h' => hBdS p hp (mem_filter.1 h').1
        have h2 := hall p (mem_union_right _ hp)
        rwa [ite_eq_right this] at h2
  rw [hset]
  exact hest

end B0101
