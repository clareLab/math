module

public import B0012.Cubic
public import B0012.AddressLower
public import B0012.OrBound
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0012
open Statements Finset

namespace Address

theorem ordered (m : ℕ) : Ordered (outerBits m) (selectors m) (query m) := by
  refine ⟨separate m, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    simp [query, Function.comp_def, (injective m).eq_iff, first, table, last]
  intro j hj
  obtain ⟨x, _, rfl⟩ := mem_image.mp hj
  simp [query, Function.comp_def, (injective m).eq_iff, table, last]

theorem necessary {k s m : ℕ} (fits : 11*m+7 ≤ k) (suff : CertificateBound k s) : m^3 ≤ s := by
  obtain ⟨f, w, closed, bad, critical⟩ := lower m
  obtain ⟨I, _, small, freeze⟩ := suff f _ _ _ _ w (ordered m) closed
    (((card_union_le ..).trans (existCount_le m)).trans fits) bad
  exact (critical I freeze).trans small

end Address

theorem cubic_sharp (k : ℕ) (large : 36 ≤ k) :
    CertificateBound k (57*(k+1)^3) ∧ ∀ s, CertificateBound k s → k^3 ≤ 22^3*s := by
  refine ⟨upper k, fun s h => ?_⟩
  let m := k/22+1
  have low := Address.necessary (m := m) (by unfold m;omega) h
  have le : k ≤ 22*m := by unfold m;omega
  exact (Nat.pow_le_pow_left le 3).trans ((mul_pow 22 m 3).trans_le
    (Nat.mul_le_mul_left _ low))

theorem failed_moves : FailedMoves :=
  ⟨fun _ _ _ _ _ _ width two cap bad => outer_certificates width two cap bad, upper,
    fun k s large small suff => absurd ((cubic_sharp k large).2 s suff) (Nat.not_le_of_lt small)⟩

theorem radius_three (k : ℕ) : radius k 3 = (k ^ 2 + 3 * k + 6) / 2 := by
  have e : k ^ 2 + 3 * k + 6 = k * (k - 1) + 2 * (2 * k + 3) := by
    cases k with
    | zero => rfl
    | succ j =>
      rw [Nat.add_sub_cancel]
      ring
  rw [e, Nat.add_mul_div_left _ _ (by decide), ← Nat.choose_two_right]
  simp [radius, sum_range_succ]
  omega

theorem or_encoding : OrEncoding := by
  refine ⟨fun m => ?_, fun f V Y width encodes => ?_⟩
  · obtain ⟨f, w, closed, reads⟩ := Address.build m
    refine ⟨f, _, _, _, w, Address.ordered m, closed, Address.inputs m, Address.existCount_le m,
      fun a => ?_⟩
    rw [reads, not_forall]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨_, mem_image_of_mem _ (mem_univ z), by simpa using hz⟩
    rintro ⟨i, hi, yes⟩
    obtain ⟨z, _, rfl⟩ := mem_image.mp hi
    exact ⟨z, by simpa using yes⟩
  exact (or_lower width Y encodes).trans (radius_three V.card).le

end B0012
