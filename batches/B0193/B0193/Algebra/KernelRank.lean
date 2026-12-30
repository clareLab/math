module

public import B0193.Algebra.TruncatedNorm
import Mathlib.GroupTheory.Index

public section

namespace B0193

theorem multiples_eq_bot_iff (p : ℕ) (M : Type) [AddCommGroup M] :
    multiples p ℤ M = ⊥ ↔ ∀ x : M, p • x = 0 := by
  constructor
  · intro h x
    have hm : (p : ℤ) • x ∈ multiples p ℤ M :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    rwa [h, Submodule.mem_bot, Nat.cast_smul_eq_nsmul] at hm
  · intro h
    apply eq_bot_iff.mpr
    apply Submodule.smul_le.mpr
    intro a ha x _
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [Submodule.mem_bot, mul_smul, Nat.cast_smul_eq_nsmul, h]

theorem rank_le_card (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Finite M] :
    let t := quotientRank p (⊥ : Submodule ℤ M)
    p ^ t ≤ Nat.card M ∧ (p ^ t = Nat.card M ↔ ∀ x : M, p • x = 0) := by
  intro t
  let Z := multiples p ℤ M
  let B : Submodule ℤ M := ⊥
  have : Finite (M ⧸ B) := Finite.of_surjective B.mkQ B.mkQ_surjective
  have : Finite (M ⧸ (B ⊔ Z)) := finite_quotient_of_le le_sup_left
  have he : Nat.card (M ⧸ Z) = p ^ t := by
    simpa only [bot_sup_eq] using card_reduction p (⊥ : Submodule ℤ M)
  have hb : Nat.card (M ⧸ B) = Nat.card M := Nat.card_congr (B.quotEquivOfEqBot rfl).toEquiv
  rw [← he, ← hb, ← multiples_eq_bot_iff]
  refine ⟨index_le_of_le (show B ≤ Z from bot_le), ?_⟩
  change Nat.card (M ⧸ Z) = Nat.card (M ⧸ B) ↔ Z = B
  exact ⟨fun h => (eq_of_index_eq (show B ≤ Z from bot_le) h.symm).symm,
    fun h => by rw [h]⟩

theorem kernel_rank : Statements.KernelRank := by
  intro p a b hp A B _ _ _ _ ha hb f hf t
  have hcard : Nat.card f.ker * p ^ b = p ^ a := by
    rw [← ha, ← hb]
    exact AddSubgroup.card_ker_mul_card_of_surjective hf
  obtain ⟨hle, he⟩ := rank_le_card p f.ker
  have hpos : 0 < p ^ b := pow_pos hp.out.pos b
  constructor
  · apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    rw [add_comm, pow_add, ← hcard]
    exact Nat.mul_le_mul_right _ hle
  · rw [← (Nat.pow_right_injective hp.out.one_lt).eq_iff, add_comm, pow_add, ← hcard,
      mul_left_inj' hpos.ne']
    exact he

end B0193
