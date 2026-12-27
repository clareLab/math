module

public import B0141.DyadicLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter Statements
open scoped Classical
noncomputable section

theorem countUpTo_add_le (P : ℕ → Prop) (n m : ℕ)
    (pos : 1 ≤ n) (le : 2*n ≤ m+1) :
    countUpTo P (n-1)+((Ico n (2*n)).filter P).card ≤ countUpTo P m := by
  let L := (Icc 1 (n-1)).filter P
  let R := (Ico n (2*n)).filter P
  have dis : Disjoint L R := by
    refine disjoint_left.mpr fun i l r => ?_
    have := (mem_Icc.mp (mem_filter.mp l).1).2
    have := (mem_Ico.mp (mem_filter.mp r).1).1
    omega
  change L.card+R.card ≤ _
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro i hi
  rcases mem_union.mp hi with a|b
  · obtain ⟨entry, h⟩ := mem_filter.mp a
    obtain ⟨l, r⟩ := mem_Icc.mp entry
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l, by omega⟩, h⟩
  obtain ⟨entry, h⟩ := mem_filter.mp b
  obtain ⟨l, r⟩ := mem_Ico.mp entry
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h⟩

theorem countUpTo_ge (P : ℕ → Prop) {α β : ℝ} (pos : 0 < β) (gap : β < α)
    (win : ∀ᶠ n : ℕ in atTop, α*n ≤ (((Ico n (2*n)).filter P).card:ℝ)) :
    ∃ C : ℝ, ∀ n : ℕ, β*n ≤ countUpTo P n+C := by
  obtain ⟨L, h⟩ := eventually_atTop.mp win
  obtain ⟨B, hb⟩ := exists_nat_gt (β/(α-β))
  let T := L+B+2
  refine ⟨β*(2*T), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n (2*T) with small|large
    · have cmp : (n:ℝ) ≤ 2*T := by exact_mod_cast small
      exact (mul_le_mul_of_nonneg_left cmp pos.le).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    let i := (n+1)/2
    have gt : T ≤ i := by unfold i;omega
    have big : 1 ≤ i := by unfold T at gt;omega
    have b : β/(α-β) ≤ i := hb.le.trans (Nat.cast_le.mpr (by unfold T at gt;omega))
    have step := (div_le_iff₀ (sub_pos.mpr gap)).mp b
    have prior := ih (i-1) (by unfold i;omega)
    rw [Nat.cast_sub big, Nat.cast_one] at prior
    have bd := Nat.cast_le (α:=ℝ) |>.mpr (countUpTo_add_le P i n big (by unfold i;omega))
    rw [Nat.cast_add] at bd
    have size : (n:ℝ) ≤ 2*i := by exact_mod_cast (show n ≤ 2*i by unfold i;omega)
    linarith only [prior, step, bd, h i (by unfold T at gt; omega),
      mul_le_mul_of_nonneg_left size pos.le]

theorem eventually_countUpTo_gt (P : ℕ → Prop) {α β : ℝ} (pos : 0 < β)
    (gap : β < α)
    (win : ∀ᶠ n : ℕ in atTop, α*n ≤ (((Ico n (2*n)).filter P).card:ℝ)) :
    ∀ᶠ x : ℝ in atTop, β*x < countUpTo P ⌊x⌋₊ := by
  let γ := (α+β)/2
  have lower : β < γ := by unfold γ;linarith
  obtain ⟨C, bd⟩ := countUpTo_ge P (pos.trans lower) (by unfold γ;linarith : γ < α) win
  filter_upwards [eventually_gt_atTop ((C+γ)/(γ-β))] with x h
  have g := (div_lt_iff₀ (sub_pos.mpr lower)).mp h
  linarith only [g, bd ⌊x⌋₊, mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) (pos.trans lower)]

theorem hasPrimitiveDivisor_of {b n X : ℕ} (h : HasNewPrimeFactorAbove b X n) :
    HasPrimitiveDivisor b n := by
  obtain ⟨p, pr, _, dv, no⟩ := h
  exact ⟨p, pr.one_lt, dv, fun m _ l => pr.coprime_iff_not_dvd.mpr (no m l)⟩

theorem primitive_divisor_density {b : ℕ} (hb : b = 1 ∨ b = 3) :
    ∀ᶠ x : ℝ in atTop, 0.557*x < countUpTo (HasPrimitiveDivisor b) ⌊x⌋₊ := by
  apply eventually_countUpTo_gt (HasPrimitiveDivisor b) (by norm_num)
    (by norm_num : (0.557:ℝ) < 0.5571)
  filter_upwards [dyadicCount_newPrime_ge hb (by decide : 4 ≤ 4)] with N h
  unfold Statements.dyadicCount at h
  apply h.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, hasPrimitiveDivisor_of (mem_filter.mp hx).2⟩

end
end B0141
