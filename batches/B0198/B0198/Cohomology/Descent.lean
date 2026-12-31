module

public import B0198.Cohomology.Transfer
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

theorem coprimeDescent : Statements.CoprimeDescent := by
  intro G M _ _ _ _ _ H _ ho c hc hs n hn h
  obtain ⟨b, hb, db⟩ := transfer G M H ho c hc hs
  obtain ⟨a, ha, da⟩ := h
  let u := Nat.gcdA H.index n
  let v := Nat.gcdB H.index n
  have huv : (H.index : ℤ) * u + (n : ℤ) * v = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hn.gcd_eq_one, Nat.cast_one]
  refine ⟨fun g => u • b g + v • a g,
    hb.comp₂ ha (fun x y => u • x + v • y), ?_⟩
  intro g h
  dsimp only
  rw [smul_add, smul_comm g u, smul_comm g v]
  calc
    _ = u • (b g + g • b h - b (g * h)) + v • (a g + g • a h - a (g * h)) := by
      rw [smul_sub, smul_add, smul_sub, smul_add]
      abel
    _ = ((H.index : ℤ) * u + (n : ℤ) * v) • c g h := by
      rw [db, da, add_smul, mul_comm _ u, mul_comm _ v, mul_smul, mul_smul,
        natCast_zsmul, natCast_zsmul]
      rfl
    _ = _ := by rw [huv, one_smul]

end B0198.Cohomology
