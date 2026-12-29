module

public import B0057.Failure
public import B0057.PrimeField
public import B0057.PrimeSquare

@[expose] public section

namespace B0057

open Statements

theorem strongInverseFailsPrimeField : StrongInverseFailsPrimeField := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
  have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
    rw [show p + 3 + t - p - 1 = t + 2 by omega]
    nlinarith
  exact strongInverseFails_of_admissible (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
    (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) hk)

theorem strongInverseFailsPrimeSquare : StrongInverseFailsPrimeSquare := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
    rw [show t + 2 - 1 = t + 1 by omega]
    nlinarith
  obtain ⟨c, hc, h⟩ := strongInverseFails_of_admissible (q := p ^ 2) (e := 2) rfl (by norm_num)
    (by omega) le_rfl (by omega) (by omega) hba (PrimeSquare.admissible (t + 2) hk)
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, hP₀, hg, H, hH, hHp⟩ := hn₀ n hn
  refine ⟨f, hf1, hP₀, hg, H, ?_, hHp⟩
  have e : ((p ^ 2 : ℕ) : ℝ) ^ (n * M) = (p : ℝ) ^ (2 * n * M) := by
    push_cast
    rw [← pow_mul, mul_assoc]
  rw [← e]
  exact hH

end B0057
