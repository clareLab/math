module

public import B0141.PrimeIntervalSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat
open scoped Classical
noncomputable section

variable {N p i : ℕ}

def rootCount (p : ℕ) : ℕ := (rootSet 0 p).card

def localDensity (p : ℕ) : ℝ := rootCount p / p

theorem value_modEq {M s : ℕ} (b : ℕ) (h : N + i ≡ M + s [MOD p]) :
    value b N i ≡ value b M s [MOD p] :=
  (h.pow 2).add_right b

theorem card_rootSet_le_of_shift {M s : ℕ} (hp : 0 < p)
    (h : ∀ r, M + (r + s) % p ≡ N + r [MOD p]) : (rootSet N p).card ≤ (rootSet M p).card := by
  refine card_le_card_of_injOn (fun r => (r + s) % p) ?_ ?_
  · intro r hr
    have hr' := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    have e1 := value_modEq 1 (h r)
    have e3 := value_modEq 3 (h r)
    exact ((e1.mul e3).dvd_iff (dvd_refl p)).mpr hr'
  · intro r hr t ht e
    have r' := mem_range.mp (mem_filter.mp hr).1
    have t' := mem_range.mp (mem_filter.mp ht).1
    have m : r + s ≡ t + s [MOD p] := e
    exact (Nat.ModEq.add_right_cancel' s m).eq_of_lt_of_lt r' t'

theorem rootSet_card_eq (hp : 0 < p) (N : ℕ) : (rootSet N p).card = rootCount p := by
  refine le_antisymm (card_rootSet_le_of_shift (s := N) hp fun r => ?_)
    (card_rootSet_le_of_shift (s := p - N % p) hp fun r => ?_)
  · rw [zero_add, add_comm N r]
    exact Nat.mod_modEq _ _
  · have a : N + (r + (p - N % p)) % p ≡ N + (r + (p - N % p)) [MOD p] :=
      (Nat.mod_modEq _ _).add_left N
    refine a.trans ?_
    have b : N + (r + (p - N % p)) = 0 + r + p * (N / p + 1) := by
      have := Nat.mod_add_div N p
      have := Nat.mod_lt N hp
      rw [Nat.mul_add, mul_one]
      omega
    rw [b]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right (0 + r) _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact Dvd.intro _ rfl)).symm

theorem rootCount_two : rootCount 2 = 1 := by decide

theorem rootCount_three : rootCount 3 = 1 := by decide

theorem rootCount_eq (hp : p.Prime) (big : 3 < p) :
    (rootCount p : ℝ) = rootWeight 1 p + rootWeight 3 p := by
  rw [← rootSet_card_eq hp.pos 0]
  exact rootSet_card hp big

theorem rootCount_le_four (hp : p.Prime) : rootCount p ≤ 4 := by
  by_cases big : 3 < p
  · have e := rootCount_eq hp big
    have := rootWeight_le_two 1 p
    have := rootWeight_le_two 3 p
    have : (rootCount p : ℝ) ≤ 4 := by linarith
    exact_mod_cast this
  · interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [rootCount_two]; omega
    · rw [rootCount_three]; omega

theorem rootCount_lt (hp : p.Prime) : rootCount p < p := by
  by_cases big : 4 < p
  · exact (rootCount_le_four hp).trans_lt big
  · interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [rootCount_two]; omega
    · rw [rootCount_three]; omega
    · exact absurd hp (by decide)

theorem localDensity_nonneg (p : ℕ) : 0 ≤ localDensity p := by
  unfold localDensity
  positivity

theorem localDensity_lt_one (hp : p.Prime) : localDensity p < 1 := by
  unfold localDensity
  have : (rootCount p : ℝ) < p := by exact_mod_cast rootCount_lt hp
  rw [div_lt_one (by exact_mod_cast hp.pos)]
  exact this

theorem localDensity_le (hp : p.Prime) : localDensity p ≤ 4 / p := by
  unfold localDensity
  have : (rootCount p : ℝ) ≤ 4 := by exact_mod_cast rootCount_le_four hp
  exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)

theorem localDensity_two : localDensity 2 = 1 / 2 := by
  simp [localDensity, rootCount_two]

theorem localDensity_three : localDensity 3 = 1 / 3 := by
  simp [localDensity, rootCount_three]

theorem localDensity_eq (hp : p.Prime) (big : 3 < p) :
    localDensity p = rootWeight 1 p / p + rootWeight 3 p / p := by
  rw [localDensity, rootCount_eq hp big, add_div]

theorem localDensity_le_half (hp : p.Prime) : localDensity p ≤ 1 / 2 := by
  by_cases big : 7 < p
  · refine (localDensity_le hp).trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast hp.pos) (by norm_num)]
    have : (8:ℝ) ≤ p := by exact_mod_cast big
    linarith
  · have five : rootCount 5 = 2 := by decide
    have seven : rootCount 7 = 2 := by decide
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [localDensity_two]
    · rw [localDensity_three]; norm_num
    · exact absurd hp (by decide)
    · rw [localDensity, five]; norm_num
    · exact absurd hp (by decide)
    · rw [localDensity, seven]; norm_num

theorem dvd_iff_mem_rootSet (hp : 0 < p) :
    p ∣ value 1 N i * value 3 N i ↔ i % p ∈ rootSet N p :=
  (mod_mem_rootSet hp).symm

theorem not_dvd_of_localDensity_eq_zero (hp : p.Prime) (h : localDensity p = 0) :
    ¬p ∣ value 1 N i * value 3 N i := by
  intro d
  have m := (dvd_iff_mem_rootSet hp.pos).mp d
  have c : rootCount p = 0 := by
    unfold localDensity at h
    rcases div_eq_zero_iff.mp h with h | h
    · exact_mod_cast h
    · exact absurd h (by exact_mod_cast hp.pos.ne')
  rw [← rootSet_card_eq hp.pos N, Finset.card_eq_zero] at c
  rw [c] at m
  exact absurd m (Finset.notMem_empty _)

theorem card_common_divisors {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    |(((range N).filter fun i => ∀ p ∈ T, p ∣ value 1 N i * value 3 N i).card : ℝ) -
      N * ∏ p ∈ T, localDensity p| ≤ 4 ^ T.card := by
  have e : ((range N).filter fun i => ∀ p ∈ T, p ∣ value 1 N i * value 3 N i) =
      (range N).filter fun i => ∀ p ∈ T, i % p ∈ rootSet N p := by
    refine filter_congr fun i _ => ?_
    exact forall₂_congr fun p hp => dvd_iff_mem_rootSet (hT p hp).pos
  have b := residueOffsets_prod_card_bounds (N := N) hT
      (R := rootSet N) fun p _ => filter_subset _ _
  have c : ∀ p ∈ T, ((rootSet N p).card : ℝ) = rootCount p := fun p hp => by
    rw [rootSet_card_eq (hT p hp).pos N]
  have h1 : ∏ p ∈ T, ((rootSet N p).card : ℝ) / p = ∏ p ∈ T, localDensity p :=
    prod_congr rfl fun p hp => by rw [c p hp]; rfl
  have h2 : ∏ p ∈ T, ((rootSet N p).card : ℝ) ≤ 4 ^ T.card := by
    rw [show (4:ℝ) ^ T.card = ∏ _p ∈ T, (4:ℝ) from (prod_const _).symm]
    refine prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
    rw [c p hp]
    exact_mod_cast rootCount_le_four (hT p hp)
  rw [h1] at b
  rw [e]
  exact b.trans h2

theorem prime_dvd_both {x : ℕ} (_hp : p.Prime) (two : 2 < p) (h1 : p ∣ x ^ 2 + 1)
    (h3 : p ∣ x ^ 2 + 3) : False := by
  have d := Nat.dvd_sub h3 h1
  rw [show x ^ 2 + 3 - (x ^ 2 + 1) = 2 by omega] at d
  exact absurd (Nat.le_of_dvd (by norm_num) d) (by omega)

end
end B0141
