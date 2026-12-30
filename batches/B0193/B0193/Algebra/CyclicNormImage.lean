module

public import B0193.Algebra.CyclicPeriod

public section

namespace B0193

open Submodule

theorem cyclic_norm_image : Statements.CyclicNormImage := by
  intro p B m hp R M _ _ _ _ _ h hpR hf hc hm hh
  let I := Ideal.span {(p : R)}
  let V := multiples p R M
  let P := ∑ j ∈ Finset.range p, h ^ (p ^ m * j)
  have he (x : M) : P x - (p : R) • x ∈ I • V := by
    have hs : (∑ j ∈ Finset.range p, ((h ^ (p ^ m * j)) x - x)) ∈
        Ideal.span {(p : R) ^ 2} • (⊤ : Submodule R M) :=
      Submodule.sum_mem _ (fun j _ => cyclic_power_congruent p B m h hf hc hm hh x j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul R, sq, ← Ideal.span_singleton_mul_span_singleton,
      Submodule.mul_smul] at hs
    unfold P
    rw [LinearMap.sum_apply]
    exact hs
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : (p : R) • x ∈ V := smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
    have hu : I • V ≤ V := smul_le_right
    exact (V.sub_mem_iff_left hx).mp (hu (he x))
  · apply le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      ((Ring.jacobson R).span_singleton_le_iff_mem.mpr hpR)
    intro x hx
    rw [multiples, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact mem_sup.mpr ⟨P y, ⟨y, rfl⟩, _, (I • V).neg_mem (he y), by abel⟩

end B0193
