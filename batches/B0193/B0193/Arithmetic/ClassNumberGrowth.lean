module

public import B0193.Arithmetic.PrimaryClassOrder
public import B0193.Arithmetic.PrimaryClassNorm
public import B0193.Algebra.KernelRank

public section

namespace B0193

open NumberField

theorem class_number_growth : Statements.ClassNumberGrowth := by
  intro p hp K L _ _ _ _ f a b c t
  have hq : IsPGroup p (PrimaryClasses p K ⧸ f.range) :=
    CommGroup.primaryComponent.isPGroup.to_quotient _
  have hc : Nat.card (PrimaryClasses p K ⧸ f.range) = p ^ c := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hq
    unfold c
    rw [hn, hp.out.factorization_pow, Finsupp.single_eq_same]
  have hb : Nat.card f.ker * p ^ b = p ^ (a + c) := by
    rw [pow_add, show p ^ a = Nat.card (PrimaryClasses p L) from (primary_class_order p L).symm,
      show p ^ b = Nat.card (PrimaryClasses p K) from (primary_class_order p K).symm,
      ← hc, ← Subgroup.card_ker_mul_card_range f,
      Subgroup.card_eq_card_quotient_mul_card_subgroup f.range, mul_comm (Nat.card (_ ⧸ _)),
      mul_assoc]
  obtain ⟨hle, he⟩ := rank_le_card p (Additive f.ker)
  change p ^ t ≤ Nat.card f.ker at hle
  have hpos : 0 < p ^ b := pow_pos hp.out.pos b
  constructor
  · apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    rw [add_comm b t, pow_add, ← hb]
    exact Nat.mul_le_mul_right _ hle
  · rw [← (Nat.pow_right_injective hp.out.one_lt).eq_iff, add_comm b t, pow_add, ← hb,
      mul_left_inj' hpos.ne']
    exact he

theorem surjective_norm_growth {p : ℕ} [Fact p.Prime] {K L : Type}
    [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (hs : Function.Surjective (primaryNorm p K L)) :
    let a := (classNumber L).factorization p
    let b := (classNumber K).factorization p
    let H := (primaryNorm p K L).ker
    let t := quotientRank p (⊥ : Submodule ℤ (Additive H))
    b + t ≤ a ∧ (b + t = a ↔ ∀ x : H, x ^ p = 1) := by
  have hc : Nat.card (PrimaryClasses p K ⧸ (primaryNorm p K L).range) = 1 := by
    rw [MonoidHom.range_eq_top.mpr hs]
    exact Subgroup.index_top
  simpa only [hc, Nat.factorization_one, Finsupp.zero_apply, add_zero] using
    class_number_growth p K L (primaryNorm p K L)

end B0193
