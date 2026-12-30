module

public import B0193.Algebra.TorsionReduction
public import B0193.Algebra.PowerIndex
import Mathlib.Algebra.CharP.Lemmas

public section

namespace B0193

open Submodule IsLocalRing

theorem cyclic_ideal (p m : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] (h : R) :
    Ideal.span {(p : R), h ^ (p ^ m) - 1} =
      Ideal.span {(p : R)} ⊔ Ideal.span {(h - 1) ^ (p ^ m)} := by
  let I := Ideal.span {(p : R)}
  have hm : h ^ (p ^ m) - 1 - (h - 1) ^ (p ^ m) ∈ I := by
    rw [← Ideal.Quotient.eq]
    rcases subsingleton_or_nontrivial (R ⧸ I) with hs | ht
    · exact Subsingleton.elim _ _
    have hz : (p : R ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
    rw [map_sub, map_pow, map_one, map_pow, map_sub, map_one, sub_pow_char_pow, one_pow]
  rw [Ideal.span_insert]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact mem_sup.mpr ⟨_, hm, _, Ideal.mem_span_singleton_self _, sub_add_cancel _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact mem_sup.mpr ⟨_, I.neg_mem hm, _, Ideal.mem_span_singleton_self _,
      by rw [neg_sub, sub_add_cancel]⟩

theorem cyclic_reduction : Statements.CyclicReduction := by
  intro p hp R M _ _ _ _ _ _ _ h hdim hfin
  obtain ⟨e, he⟩ := torsion_reduction R M hdim
  refine ⟨e, ?_⟩
  intro V Q
  refine ⟨he p, fun m => ?_⟩
  let L := Ideal.span {(p : R)} • (⊤ : Submodule R V)
  have : Module.Finite R V := .of_fg (IsNoetherian.noetherian _)
  have hv : Finite (V ⧸ (Ideal.span {(p : R), h - 1} • (⊤ : Submodule R V))) := by
    apply finite_of_maximal_support (R := R)
    intro q hq
    rw [Module.support_quotient] at hq
    apply eq_maximalIdeal
    apply maximal_of_finite_support (M := M ⧸
      (Ideal.span {(p : R), h - 1} • (⊤ : Submodule R M))) q
    rw [Module.support_quotient]
    exact ⟨Module.support_subset_of_injective V.subtype V.subtype_injective hq.1, hq.2⟩
  rw [Ideal.span_insert, Submodule.sup_smul] at hv
  have hb := power_index_bound L (h - 1) (p ^ m)
  unfold Q
  rw [cyclic_ideal p m, cyclic_ideal p 0, pow_zero, Submodule.sup_smul, Submodule.sup_smul]
  exact hb

end B0193
