module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace B0187

noncomputable def twoAdicValuation (x : ℤ) : ℕ := padicValInt 2 (3 * x + 1)

def IsShiftClass (e : ℕ) (x : ℤ) : Prop := (2 : ℤ) ^ (e + 2) ∣ 3 * (x - 2 ^ e) + 1

instance (e : ℕ) (x : ℤ) : Decidable (IsShiftClass e x) :=
  inferInstanceAs (Decidable ((2 : ℤ) ^ (e + 2) ∣ 3 * (x - 2 ^ e) + 1))

theorem pow_dvd_iff_le_twoAdicValuation (m : ℕ) (x : ℤ) :
    (2 : ℤ) ^ m ∣ 3 * x + 1 ↔ m ≤ twoAdicValuation x := by
  have h := padicValInt_dvd_iff (p := 2) m (3 * x + 1)
  push_cast at h
  rw [h, twoAdicValuation]
  have : 3 * x + 1 ≠ 0 := by omega
  simp [this]

theorem twoAdicValuation_eq_iff (m : ℕ) (x : ℤ) :
    twoAdicValuation x = m ↔ (2 : ℤ) ^ m ∣ 3 * x + 1 ∧ ¬ (2 : ℤ) ^ (m + 1) ∣ 3 * x + 1 := by
  rw [pow_dvd_iff_le_twoAdicValuation, pow_dvd_iff_le_twoAdicValuation]
  omega

theorem not_two_mul_pow_dvd_three_mul_pow (e : ℕ) : ¬ (2 : ℤ) ^ (e + 1) ∣ 3 * 2 ^ e := by
  rw [pow_succ, mul_comm (3 : ℤ), mul_dvd_mul_iff_left (by positivity)]
  norm_num

theorem twoAdicValuation_eq_of_dvd {x y : ℤ} (h : (2 : ℤ) ^ (twoAdicValuation x + 1) ∣ y - x) :
    twoAdicValuation y = twoAdicValuation x := by
  have hx := (twoAdicValuation_eq_iff _ x).1 rfl
  have h3 : 3 * y + 1 = (3 * x + 1) + 3 * (y - x) := by ring
  have hd : (2 : ℤ) ^ (twoAdicValuation x + 1) ∣ 3 * (y - x) := dvd_mul_of_dvd_right h 3
  rw [twoAdicValuation_eq_iff, h3]
  refine ⟨dvd_add hx.1 ((pow_dvd_pow 2 (Nat.le_succ _)).trans hd), fun h' => hx.2 ?_⟩
  exact (dvd_add_left hd).1 h'

theorem twoAdicValuation_of_isShiftClass {e : ℕ} {x : ℤ} (h : IsShiftClass e x) :
    twoAdicValuation x = e := by
  have h3 : 3 * x + 1 = (3 * (x - 2 ^ e) + 1) + 3 * 2 ^ e := by ring
  rw [twoAdicValuation_eq_iff, h3]
  refine ⟨dvd_add ((pow_dvd_pow 2 (by omega)).trans h) (dvd_mul_left _ _), fun h' => ?_⟩
  exact not_two_mul_pow_dvd_three_mul_pow e
    ((dvd_add_right ((pow_dvd_pow 2 (by omega)).trans h)).1 h')

theorem isShiftClass_iff_of_dvd {e : ℕ} {x y : ℤ} (h : (2 : ℤ) ^ (e + 2) ∣ y - x) :
    IsShiftClass e y ↔ IsShiftClass e x := by
  have h3 : 3 * (y - 2 ^ e) + 1 = (3 * (x - 2 ^ e) + 1) + 3 * (y - x) := by ring
  rw [IsShiftClass, IsShiftClass, h3]
  exact dvd_add_left (dvd_mul_of_dvd_right h 3)

theorem pow_succ_dvd_iff_parity (m : ℕ) (x : ℤ) (h : (2 : ℤ) ^ m ∣ 3 * x + 1) :
    (2 : ℤ) ^ (m + 1) ∣ 3 * x + 1 ↔
      ¬ ((Even (twoAdicValuation x) ↔ Even m) ∧
        (Even (twoAdicValuation (x + 2 ^ (m + 1))) ↔ Even m)) := by
  rw [pow_dvd_iff_le_twoAdicValuation] at h
  rw [pow_dvd_iff_le_twoAdicValuation]
  rcases Nat.lt_or_ge m (twoAdicValuation x) with hlt | hge
  · refine iff_of_true hlt fun hp => ?_
    rcases Nat.lt_or_ge (m + 1) (twoAdicValuation x) with hlt' | hge'
    · have hv : twoAdicValuation (x + 2 ^ (m + 1)) = m + 1 := by
        have hx := (pow_dvd_iff_le_twoAdicValuation (m + 2) x).2 hlt'
        have h3 : 3 * (x + 2 ^ (m + 1)) + 1 = (3 * x + 1) + 3 * 2 ^ (m + 1) := by ring
        rw [twoAdicValuation_eq_iff, h3]
        refine ⟨dvd_add ((pow_dvd_pow 2 (by omega)).trans hx) (dvd_mul_left _ _), fun h' => ?_⟩
        exact not_two_mul_pow_dvd_three_mul_pow (m + 1) ((dvd_add_right hx).1 h')
      have := hp.2
      rw [hv, Nat.even_add_one] at this
      tauto
    · have hv : twoAdicValuation x = m + 1 := by omega
      have := hp.1
      rw [hv, Nat.even_add_one] at this
      tauto
  · have hv : twoAdicValuation x = m := by omega
    refine iff_of_false (by omega) fun hn => hn ⟨by rw [hv], ?_⟩
    have hs : twoAdicValuation (x + 2 ^ (m + 1)) = twoAdicValuation x :=
      twoAdicValuation_eq_of_dvd (by rw [hv]; simp)
    rw [hs, hv]

theorem isCoprime_three_two_pow (m : ℕ) : IsCoprime (3 : ℤ) (2 ^ m) :=
  IsCoprime.pow_right ⟨1, -1, by norm_num⟩

theorem dvd_three_mul_sub_add_one_iff {m : ℕ} {a b : ℤ} (hab : a * 3 + b * 2 ^ m = 1)
    (x y : ℤ) : (2 : ℤ) ^ m ∣ 3 * (y - (x + a)) + 1 ↔ (2 : ℤ) ^ m ∣ y - x := by
  have h3 : 3 * (y - (x + a)) + 1 = 3 * (y - x) + b * 2 ^ m := by linear_combination -hab
  rw [h3, dvd_add_left (dvd_mul_left _ _)]
  exact ⟨fun h => (isCoprime_three_two_pow m).symm.dvd_of_dvd_mul_left h,
    fun h => dvd_mul_of_dvd_right h 3⟩

theorem exists_residue_of_three_mul (m : ℕ) (s : ℤ) :
    ∃ x : ℤ, ∀ y, (2 : ℤ) ^ m ∣ 3 * (y - s) + 1 ↔ (2 : ℤ) ^ m ∣ y - x := by
  obtain ⟨a, b, hab⟩ := isCoprime_three_two_pow m
  refine ⟨s - a, fun y => ?_⟩
  rw [← dvd_three_mul_sub_add_one_iff hab, sub_add_cancel]

theorem exists_three_mul_of_residue (m : ℕ) (x : ℤ) :
    ∃ s : ℤ, ∀ y, (2 : ℤ) ^ m ∣ y - x ↔ (2 : ℤ) ^ m ∣ 3 * (y - s) + 1 := by
  obtain ⟨a, b, hab⟩ := isCoprime_three_two_pow m
  exact ⟨x + a, fun y => (dvd_three_mul_sub_add_one_iff hab x y).symm⟩

theorem sum_residue_indicator {R : Type*} [AddCommMonoid R] [One R] (m : ℕ) (x y : ℤ) :
    ∑ t ∈ Finset.range (2 ^ m), (if (2 : ℤ) ^ m ∣ y - t - x then (1 : R) else 0) = 1 := by
  classical
  have hq : (0 : ℤ) < 2 ^ m := by positivity
  set t₀ : ℕ := ((y - x) % 2 ^ m).toNat with ht₀
  have ht₀' : ((t₀ : ℕ) : ℤ) = (y - x) % 2 ^ m := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have key : ∀ t ∈ Finset.range (2 ^ m), ((2 : ℤ) ^ m ∣ y - t - x ↔ t = t₀) := by
    intro t ht
    have htl : (t : ℤ) < 2 ^ m := by exact_mod_cast Finset.mem_range.1 ht
    have hmod : (t : ℤ) % 2 ^ m = t := Int.emod_eq_of_lt (by positivity) htl
    rw [show y - t - x = (y - x) - t by ring, Int.dvd_iff_emod_eq_zero,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hmod, ← ht₀']
    constructor <;> intro h <;> omega
  have hmem : t₀ ∈ Finset.range (2 ^ m) := by
    have h₁ : ((t₀ : ℕ) : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
      rw [ht₀']
      push_cast
      exact Int.emod_lt_of_pos _ hq
    exact Finset.mem_range.2 (by exact_mod_cast h₁)
  rw [Finset.sum_eq_single_of_mem t₀ hmem fun t ht hne => by
    rw [ite_eq_right fun h => hne ((key t ht).1 h)], ite_eq_left ((key t₀ hmem).2 rfl)]

end B0187
