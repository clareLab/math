module

public import B0141.Mertens
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {x p e a c b K : ℕ}

theorem two_ne_zero_of_odd (big : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have d : ¬p ∣ 2 := fun h => big.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp d

theorem mod_four_of_dvd (prime : p.Prime) (big : 2 < p) (dv : p ∣ x^2+1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨prime⟩
  have root : (x : ZMod p)^2 = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have nz : (x : ZMod p) ≠ 0 := by
    intro eq
    simp [eq] at root
  have odd := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  by_contra no
  have e := ZMod.pow_card_sub_one_eq_one nz
  rw [show p-1 = 2 * (2 * (p/4) + 1) by omega, pow_mul, root, pow_succ, pow_mul] at e
  have bad : (-1 : ZMod p) = 1 := by simpa using e
  have zero : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat, show (2 : ZMod p) = 1+1 by norm_num]
    simpa only [bad] using neg_add_cancel (1 : ZMod p)
  exact (not_le_of_gt big) (Nat.le_of_dvd (by decide : 0 < 2)
    ((ZMod.natCast_eq_zero_iff _ _).mp zero))

theorem mod_three_of_dvd (prime : p.Prime) (big : 3 < p) (dv : p ∣ x^2+3) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨prime⟩
  have root : (x : ZMod p)^2 = -3 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have two := two_ne_zero_of_odd (p := p) (by omega)
  have cube : ((x - 1 : ZMod p) / 2)^3 = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 two)]
    linear_combination ((x:ZMod p) - 3)*root
  have ne : (x - 1 : ZMod p) / 2 ≠ 1 := by
    intro eq
    rw [div_eq_one_iff_eq two] at eq
    have twelve : ((12 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination root - ((x:ZMod p) + 3)*eq
    have dv12 := (ZMod.natCast_eq_zero_iff _ _).mp twelve
    rcases (Nat.Prime.dvd_mul prime).mp (show p ∣ 2^2*3 from dv12) with h|h
    · have := Nat.le_of_dvd (by decide) (prime.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega
  have nz : (x - 1 : ZMod p) / 2 ≠ 0 := by
    intro eq
    rw [eq] at cube
    simp at cube
  have e := ZMod.pow_card_sub_one_eq_one nz
  by_contra no
  have three : p % 3 = 2 := by
    have : p % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  rw [show p-1 = 3*(p/3) + 1 by omega, pow_succ, pow_mul, cube, one_pow, one_mul] at e
  exact ne e

def rootsMod (b m : ℕ) := (range m).filter fun i => m ∣ i^2+b

theorem root_cases (pr : p.Prime) (odd : 2 < p) (cop : ¬p ∣ b) (pos : 0 < e) (le : c ≤ a)
    (l : p^e ∣ a^2+b) (r : p^e ∣ c^2+b) : c ≡ a [MOD p^e] ∨ p^e ∣ a+c := by
  have eq : p^e ∣ (a+c)*(a-c) := by
    rw [← Nat.sq_sub_sq]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub l r
  by_cases h : p ∣ a+c
  · have no : ¬p ∣ a-c := by
      intro diff
      have twice := Nat.dvd_sub h diff
      rw [show a+c-(a-c) = 2*c by omega] at twice
      have unit := (pr.dvd_mul.mp twice).resolve_left
        (fun v => odd.not_ge (Nat.le_of_dvd (by decide : 0 < 2) v))
      exact cop ((Nat.dvd_add_iff_right (dvd_pow unit (by decide : 2 ≠ 0))).mpr
        ((dvd_pow_self _ pos.ne').trans r))
    exact Or.inr (((pr.coprime_iff_not_dvd.mpr no).pow_left e).dvd_of_dvd_mul_right eq)
  exact Or.inl ((Nat.modEq_iff_dvd' le).mpr
    (((pr.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_left eq))

theorem rootsMod_card_le_two (pr : p.Prime) (odd : 2 < p) (cop : ¬p ∣ b) (pos : 0 < e) :
    (rootsMod b (p^e)).card ≤ 2 := by
  let S := rootsMod b (p^e)
  rcases S.eq_empty_or_nonempty with none|⟨c, hc⟩
  · change S.card ≤ _
    rw [none, card_empty];omega
  obtain ⟨le, r⟩ := mem_filter.mp hc
  have cl := mem_range.mp le
  have sub : S ⊆ {c, p^e-c} := by
    intro a ha
    obtain ⟨hi, l⟩ := mem_filter.mp ha
    have al := mem_range.mp hi
    have alt : a ≡ c [MOD p^e] ∨ p^e ∣ a+c := by
      rcases le_total c a with o|o
      · exact (root_cases pr odd cop pos o l r).imp Nat.ModEq.symm id
      rw [add_comm]
      exact root_cases pr odd cop pos o r l
    simp only [mem_insert, mem_singleton]
    rcases alt with same|both
    · exact .inl (same.eq_of_lt_of_lt al cl)
    have h : (a+c)%(p^e) = 0 := Nat.mod_eq_zero_of_dvd both
    rcases lt_or_ge (a+c) (p^e) with s|s
    · rw [Nat.mod_eq_of_lt s] at h;omega
    rw [Nat.mod_eq_sub_mod s, Nat.mod_eq_of_lt (by omega)] at h
    omega
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

theorem rootsMod_card_le_four (hb : b = 1 ∨ b = 3) (pr : p.Prime) (pos : 0 < e) :
    (rootsMod b (p^e)).card ≤ 4 := by
  by_cases small : p^e ≤ 4
  · exact (card_le_card (filter_subset ..)).trans ((card_range _).trans_le small)
  by_cases odd : 2 < p
  · by_cases cop : p ∣ b
    · suffices rootsMod b (p^e) = ∅ by simp [this]
      have three : p = 3 := by
        rcases hb with rfl|rfl
        · exact absurd (Nat.le_of_dvd one_pos cop) (by omega)
        · exact (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp cop
      subst p
      have high : 2 ≤ e := by
        by_contra h
        exact small (by rw [show e = 1 by omega]; norm_num)
      apply eq_empty_of_forall_notMem
      intro i hi
      have v := (mem_filter.mp hi).2
      have b3 : b = 3 := by
        rcases hb with rfl|rfl
        · exact absurd cop (by norm_num)
        · rfl
      subst b
      have eq := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 3 high).trans v)
      rw [Nat.add_mod, Nat.pow_mod] at eq
      have none : ∀ i : Fin 9, (i.val^2%9+3%9)%9 ≠ 0 := by decide
      exact none ⟨_, Nat.mod_lt i (by decide)⟩ eq
    exact (rootsMod_card_le_two pr odd cop pos).trans (by decide)
  suffices rootsMod b (p^e) = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro i hi
  have v := (mem_filter.mp hi).2
  have two : p = 2 := by
    have := pr.two_le
    omega
  subst p
  have high : 3 ≤ e := lt_of_not_ge (fun h => small
    (Nat.pow_le_pow_right (by decide) (show e ≤ 2 by omega)))
  have eq := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 high).trans v)
  rw [Nat.add_mod, Nat.pow_mod] at eq
  rcases hb with rfl|rfl
  · have none : ∀ i : Fin 8, (i.val^2%8+1%8)%8 ≠ 0 := by decide
    exact none ⟨_, Nat.mod_lt i (by decide)⟩ eq
  · have none : ∀ i : Fin 8, (i.val^2%8+3%8)%8 ≠ 0 := by decide
    exact none ⟨_, Nat.mod_lt i (by decide)⟩ eq

theorem rootWeight_eq_two (hb : b = 1 ∨ b = 3) (pr : p.Prime) (big : 3 < p)
    (dv : p ∣ x^2+b) : rootWeight b p = 2 := by
  rcases hb with rfl|rfl
  · rw [rootWeight, rootModulus, ite_eq_left (rfl : (1 : ℕ) = 1),
      ite_eq_left (show p ≡ 1 [MOD 4] from mod_four_of_dvd pr (by omega) dv)]
  · rw [rootWeight, rootModulus, ite_eq_right (show (3 : ℕ) ≠ 1 by decide),
      ite_eq_left (show p ≡ 1 [MOD 3] from mod_three_of_dvd pr big dv)]

theorem not_dvd_of_big (hb : b = 1 ∨ b = 3) (big : 3 < p) : ¬p ∣ b := by
  rcases hb with rfl|rfl
  · exact fun h => by have := Nat.le_of_dvd one_pos h; omega
  · exact fun h => by have := Nat.le_of_dvd (by decide) h; omega

theorem rootsMod_card_le_weight (hb : b = 1 ∨ b = 3) (pr : p.Prime) (big : 3 < p) :
    ((rootsMod b p).card:ℝ) ≤ rootWeight b p := by
  have two := rootsMod_card_le_two pr (by omega) (not_dvd_of_big hb big) (by decide : 0 < 1)
  rw [pow_one] at two
  rcases (rootsMod b p).eq_empty_or_nonempty with none|⟨x, hx⟩
  · rw [none, card_empty, Nat.cast_zero]
    exact rootWeight_nonneg b p
  rw [rootWeight_eq_two hb pr big (mem_filter.mp hx).2]
  exact_mod_cast two

theorem shiftedRoots_card_le (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (hp : p.Prime) :
    ((shiftedRoots b K N p).card:ℝ) ≤ rootWeight b p := by
  by_cases small : p ≤ K
  · have eq : shiftedRoots b K N p = ∅ := by simp [shiftedRoots, not_lt.mpr small]
    rw [eq, card_empty, Nat.cast_zero]
    exact rootWeight_nonneg b p
  have bound : (shiftedRoots b K N p).card ≤ (rootsMod b p).card := by
    refine card_le_card_of_injOn (fun i => (N+i)%p) ?_ ?_
    · intro i hi
      have eq := ((Nat.mod_modEq (N+i) p).pow 2).add_right b
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
        (eq.dvd_iff (dvd_refl _)).mpr (mem_filter.mp hi).2.2⟩
    intro i hi j hj eq
    have same := Nat.ModEq.add_left_cancel' N (show N+i ≡ N+j [MOD p] from eq)
    exact same.eq_of_lt_of_lt (mem_range.mp (shiftedRoots_subset b K N p hi))
      (mem_range.mp (shiftedRoots_subset b K N p hj))
  exact (Nat.cast_le.mpr bound).trans (rootsMod_card_le_weight hb hp (by omega))

end
end B0141
