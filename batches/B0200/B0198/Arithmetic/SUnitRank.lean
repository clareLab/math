module

public import B0198.Arithmetic.PowerClasses
public import Mathlib.LinearAlgebra.Dimension.RankNullity

import all B0198.Arithmetic.SUnits

public section

namespace B0198.Arithmetic

open NumberField Module Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem exists_ord_classNumber (p : PrimeIdeal K) :
    ∃ x : Kˣ, ∀ q : PrimeIdeal K, ord q x =
      if q = p then (Fintype.card (ClassGroup (𝓞 K)) : ℤ) else 0 := by
  let P : IntegralIdeal K := ⟨p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩
  let n := Fintype.card (ClassGroup (𝓞 K))
  have h : (P ^ n).val.IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (P ^ n).property).mp
    change ClassGroup.mk0 (P ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x, hx⟩ := h.principal
  change (P ^ n).val = Ideal.span {x} at hx
  have hx0 : x ≠ 0 := by
    intro he
    exact nonZeroDivisors.coe_ne_zero (P ^ n)
      (hx.trans (Ideal.span_singleton_eq_bot.mpr he))
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx0), fun q => ?_⟩
  rw [ord_integral q x hx0, ← hx, show (P ^ n).val = p.asIdeal ^ n from map_pow
    (IntegralIdeal K).subtype P n, multiplicity_pow q.prime]
  change ((n * multiplicity q.asIdeal p.asIdeal : ℕ) : ℤ) = _
  rw [prime_multiplicity]
  split <;> simp [n]

theorem valuationMap_classNumber (S : Finset (PrimeIdeal K)) (v : S → ℤ) :
    (Fintype.card (ClassGroup (𝓞 K)) : ℤ) • v ∈
      (sUnits S).toAddSubgroup.toIntSubmodule.map (valuationMap S) := by
  choose x hx using (exists_ord_classNumber (K := K))
  let y := ∏ p : S, x p.val ^ v p
  refine ⟨Additive.ofMul y, ?_, ?_⟩
  · change y ∈ sUnits S
    rw [mem_sUnits]
    intro q hq
    unfold y
    rw [ord_prod]
    exact sum_eq_zero fun p _ => by
      rw [ord_zpow, hx, ite_eq_right (show q ≠ p.val from fun he => hq (he ▸ p.property)), mul_zero]
  · ext q
    rw [Pi.smul_apply, smul_eq_mul]
    change ord q.val y = _ * v q
    unfold y
    rw [ord_prod, sum_eq_single q]
    · rw [ord_zpow, hx, ite_eq_left rfl, mul_comm]
    · intro p _ hp
      rw [ord_zpow, hx, ite_eq_right (mt Subtype.ext (Ne.symm hp)), mul_zero]
    · simp

theorem valuationMap_finrank (S : Finset (PrimeIdeal K)) :
    finrank ℤ ((sUnits S).toAddSubgroup.toIntSubmodule.map (valuationMap S)) = S.card := by
  let U := (sUnits S).toAddSubgroup.toIntSubmodule.map (valuationMap S)
  suffices finrank ℤ U = finrank ℤ (S → ℤ) by simpa using this
  refine le_antisymm U.finrank_le (le_of_not_gt fun h => ?_)
  obtain ⟨v, hv⟩ := U.exists_of_finrank_lt h
  exact hv _ (by exact_mod_cast Fintype.card_ne_zero) (valuationMap_classNumber S v)

theorem sUnitRank (S : Finset (PrimeIdeal K)) :
    finrank ℤ (Additive (sUnits S)) = S.card + (Fintype.card (InfinitePlace K) - 1) := by
  let U := (sUnits S).toAddSubgroup.toIntSubmodule
  have hU : Group.FG (sUnits S) := finiteGenerationSUnits K S
  have : Module.Finite ℤ U := inferInstanceAs (Module.Finite ℤ (Additive (sUnits S)))
  have hi : Function.Injective (unitMap K) := by
    intro x y he
    exact Additive.toMul.injective (Units.ext (IsFractionRing.injective (𝓞 K) K
      (congrArg (fun z : Additive Kˣ => z.toMul.val) he)))
  have h := (LinearMap.ker ((valuationMap S).domRestrict U)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq ((valuationMap S).domRestrict U).quotKerEquivRange,
    LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have he := (Submodule.submoduleOfEquivInf (LinearMap.ker (valuationMap S)) U).finrank_eq
  unfold Submodule.submoduleOf at he
  rw [he] at h
  unfold U at h
  rw [valuationMap_finrank, sUnits_inf_ker, LinearMap.finrank_range_of_inj hi,
    NumberField.Units.finrank_eq] at h
  exact h.symm

end B0198.Arithmetic
