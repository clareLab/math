module

public import B0198.RamifiedCharacters.Defs
import B0198.RamifiedCharacters.Descent.MixedDifferences

public section

namespace B0198.RamifiedCharacters

theorem cyclic_exponent {I : Type} (j : ℕ) (x : I → ZMod (2 ^ j)) :
    (2 ^ j : ℕ) • x = 0 := by
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem cyclic_divisibility : Statements.CyclicDivisibility := by
  intro I j d x
  constructor
  · intro hx
    by_cases h : d ≤ j
    · have hdiv (i : I) : 2 ^ d ∣ (x i).val := by
        have h0 := congrFun hx i
        rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h0
        have hp : 2 ^ j ∣ 2 ^ (j-d) * (x i).val := by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          exact h0
        conv_lhs at hp => rw [← Nat.sub_add_cancel h, pow_add]
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hp
      choose y hy using hdiv
      refine ⟨fun i => (y i : ZMod (2 ^ j)), ?_⟩
      funext i
      have eq := congrArg (fun n : ℕ => (n : ZMod (2 ^ j))) (hy i)
      simpa only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
        using eq
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, one_smul] at hx
      exact ⟨0, by rw [hx, smul_zero]⟩
  · rintro ⟨y, rfl⟩
    rw [← mul_smul, ← pow_add]
    exact pow_smul_zero_of_le (by omega) (cyclic_exponent j y)

end B0198.RamifiedCharacters
