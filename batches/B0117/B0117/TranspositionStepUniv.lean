module

public import B0117.BilinearForms
public import B0117.SymmetricUniv

@[expose] public section

namespace B0117

open B0055

open Finset B0055.Statements

theorem two_ne_zero_of_ringChar_ne {K : Type} [Field K] (hK : ringChar K ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K (ringChar K)] at h'
  rcases (Nat.dvd_prime Nat.prime_two).1 h' with h1 | h1
  · have h3 : ((1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K (ringChar K) 1).2 (by rw [h1])
    exact one_ne_zero (by exact_mod_cast h3 : (1 : K) = 0)
  · exact hK h1

theorem transpositionStep_univ (d : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] (a b : Fin d) (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ≠ b →
    (Odd d ∨ d = 2 ∨ ringChar K ≠ 2) → IsSymmetricOn (univ.erase a) ⇑α →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn univ ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  by_cases hd : 3 ≤ d
  · obtain ⟨C, hC⟩ := exists_symmetric_univ hd
    refine ⟨C, fun K V _ _ _ a b α r hab hcond hα hr => hC K V a b α r hab ?_ hα hr⟩
    rcases hcond with h | h | h
    · exact Or.inl h
    · omega
    · exact Or.inr (two_ne_zero_of_ringChar_ne h)
  by_cases h2 : d = 2
  · subst h2
    refine ⟨2, fun K V _ _ _ a b α r hab _ _ hr => ?_⟩
    obtain ⟨α', hs, hα'⟩ := exists_symmetric_bilinear hab α r hr
    refine ⟨α', hs, partitionRankLE_mono (le_refl 2) hα' ?_⟩
    exact Nat.mul_le_mul_left 2 (le_trans (by omega : r ≤ 1 + r) (Nat.le_self_pow (by norm_num) _))
  refine ⟨0, fun K V _ _ _ a b α r hab => ?_⟩
  exfalso
  have h1 := a.isLt
  have h3 := b.isLt
  have h4 := Fin.val_injective.ne hab
  omega

end B0117
