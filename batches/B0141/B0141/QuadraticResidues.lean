module

public import B0141.Roots
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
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

variable {b K N p : ℕ}

theorem exists_sq_eq_neg_three (pr : p.Prime) (h : p % 3 = 1) :
    ∃ r : ZMod p, r^2 = -3 := by
  have := Fact.mk pr
  have := Fact.mk Nat.prime_three
  have dv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 dv
  have cube : (g : ZMod p)^3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have ne : (g : ZMod p) ≠ 1 := by
    intro e
    have : g = 1 := Units.val_eq_one.mp e
    rw [this, orderOf_one] at hg
    omega
  have sum : (g : ZMod p)^2 + g + 1 = 0 := by
    have prod : ((g : ZMod p) - 1)*((g : ZMod p)^2 + g + 1) = 0 := by
      linear_combination cube
    exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne)
  exact ⟨2*g+1, by linear_combination 4*sum⟩

theorem exists_root (hb : b = 1 ∨ b = 3) (pr : p.Prime)
    (w : rootWeight b p = 2) : ∃ r : ZMod p, r^2 + b = 0 := by
  have := Fact.mk pr
  rcases hb with rfl|rfl
  · have m : p ≡ 1 [MOD 4] := by
      by_contra no
      simp [rootWeight, rootModulus, no] at w
    have : p % 4 ≠ 3 := by
      have : p % 4 = 1 := m
      omega
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr this
    exact ⟨r, by push_cast; linear_combination -hr⟩
  · have m : p ≡ 1 [MOD 3] := by
      by_contra no
      simp [rootWeight, rootModulus, no] at w
    obtain ⟨r, hr⟩ := exists_sq_eq_neg_three pr m
    exact ⟨r, by push_cast; linear_combination hr⟩

theorem rootsMod_card_ge (hb : b = 1 ∨ b = 3) (pr : p.Prime) (big : 3 < p) :
    rootWeight b p ≤ (rootsMod b p).card := by
  have := Fact.mk pr
  by_cases w : rootWeight b p = 2
  swap
  · have : rootWeight b p = 0 := by
      unfold rootWeight at w ⊢
      split at w <;> simp_all
    rw [this]
    positivity
  rw [w]
  obtain ⟨r, hr⟩ := exists_root hb pr w
  have mem (s : ZMod p) (hs : s^2 + b = 0) : s.val ∈ rootsMod b p := by
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt s), ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hs
  have neg : (-r)^2 + b = 0 := by linear_combination hr
  have ne : r.val ≠ (-r).val := by
    intro e
    have same : r = -r := ZMod.val_injective p e
    have two : (2:ZMod p)*r = 0 := by linear_combination same
    have rz := (mul_eq_zero.mp two).resolve_left (two_ne_zero_of_odd (by omega))
    rw [rz] at hr
    have hz : ((b:ℕ):ZMod p) = 0 := by simpa using hr
    exact not_dvd_of_big hb big ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have sub : {r.val, (-r).val} ⊆ rootsMod b p := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · rw [h]; exact mem r hr
    · rw [mem_singleton.mp h]; exact mem (-r) neg
  have := card_le_card sub
  rw [card_pair ne] at this
  exact_mod_cast this

theorem rootsMod_card_eq (hb : b = 1 ∨ b = 3) (pr : p.Prime) (big : 3 < p) :
    ((rootsMod b p).card:ℝ) = rootWeight b p :=
  le_antisymm (rootsMod_card_le_weight hb pr big) (rootsMod_card_ge hb pr big)

theorem shiftedRoots_card_eq (hb : b = 1 ∨ b = 3) (N : ℕ) (pr : p.Prime) (big : 3 < p)
    (lt : K < p) :
    ((shiftedRoots b K N p).card:ℝ) = rootWeight b p := by
  rw [← rootsMod_card_eq hb pr big]
  have pp := pr.pos
  apply le_antisymm
  · refine Nat.cast_le.mpr (card_le_card_of_injOn (fun i => (N+i)%p) ?_ ?_)
    · intro i hi
      have eq := ((Nat.mod_modEq (N+i) p).pow 2).add_right b
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp),
        (eq.dvd_iff (dvd_refl _)).mpr (mem_filter.mp hi).2.2⟩
    intro i hi j hj eq
    have same := Nat.ModEq.add_left_cancel' N (show N+i ≡ N+j [MOD p] from eq)
    exact same.eq_of_lt_of_lt (mem_range.mp (shiftedRoots_subset b K N p hi))
      (mem_range.mp (shiftedRoots_subset b K N p hj))
  have shift (r : ℕ) : N + (r + p*N - N)%p ≡ r [MOD p] := by
    have le : N ≤ r + p*N := le_add_left (Nat.le_mul_of_pos_left N pp)
    calc N + (r + p*N - N)%p ≡ N + (r + p*N - N) [MOD p] := (Nat.mod_modEq _ p).add_left N
      _ = r + p*N := Nat.add_sub_of_le le
      _ ≡ r [MOD p] := by simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun r => (r + p*N - N)%p) ?_ ?_)
  · intro r hr
    obtain ⟨rl, dv⟩ := mem_filter.mp hr
    have v : value b N ((r + p*N - N)%p) ≡ r^2+b [MOD p] := ((shift r).pow 2).add_right b
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp), lt, (v.dvd_iff (dvd_refl _)).mpr dv⟩
  intro r hr s hs eq
  have er := shift r
  have e : (r + p*N - N)%p = (s + p*N - N)%p := eq
  rw [e] at er
  exact (er.symm.trans (shift s)).eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
    (mem_range.mp (mem_filter.mp hs).1)

end
end B0141
