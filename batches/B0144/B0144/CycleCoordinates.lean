module

public import B0144.Decoupling
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

open Finset Function

namespace B0144

variable {V : Type*} [Fintype V] (π : Equiv.Perm V)

omit [Fintype V] in
theorem isPeriodicPt_orderOf (v : V) : IsPeriodicPt π (orderOf π) v := by
  change (⇑π)^[orderOf π] v = v
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

theorem minimalPeriod_perm_pos (v : V) : 0 < minimalPeriod π v :=
  IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) (isPeriodicPt_orderOf π v)

instance minimalPeriod_neZero (v : V) : NeZero (minimalPeriod π v) :=
  ⟨(minimalPeriod_perm_pos π v).ne'⟩

theorem minimalPeriod_eq_of_sameCycle {r v : V} (h : π.SameCycle r v) :
    minimalPeriod π v = minimalPeriod π r := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow]
  exact minimalPeriod_apply_iterate
    (mk_mem_periodicPts (orderOf_pos π) (isPeriodicPt_orderOf π r)) n

def cycleCoord (r : V) (i : ZMod (minimalPeriod π r)) : V :=
  (⇑π)^[i.val] r

theorem cycleCoord_injective (r : V) : Injective (cycleCoord π r) := by
  intro i j h
  apply ZMod.val_injective
  exact iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i) (ZMod.val_lt j) h

omit [Fintype V] in
theorem cycleCoord_natCast (r : V) (n : ℕ) :
    cycleCoord π r (n : ZMod (minimalPeriod π r)) = (⇑π)^[n] r := by
  unfold cycleCoord
  rw [ZMod.val_natCast, iterate_mod_minimalPeriod_eq]

theorem apply_cycleCoord (r : V) (i : ZMod (minimalPeriod π r)) :
    π (cycleCoord π r i) = cycleCoord π r (i + 1) := by
  have h : i + 1 = ((i.val + 1 : ℕ) : ZMod (minimalPeriod π r)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, cycleCoord_natCast, iterate_succ_apply']
  rfl

omit [Fintype V] in
theorem sameCycle_cycleCoord (r : V) (i : ZMod (minimalPeriod π r)) :
    π.SameCycle r (cycleCoord π r i) :=
  ⟨(i.val : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; rfl⟩

theorem exists_cycleCoord_eq {r v : V} (h : π.SameCycle r v) :
    ∃ i, cycleCoord π r i = v := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rw [cycleCoord_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
theorem sum_ite_sameCycle (r : V) (F : V → ℝ) :
    ∑ v, (if π.SameCycle r v then F v else 0) = ∑ i, F (cycleCoord π r i) := by
  rw [← sum_filter]
  have himg : univ.filter (π.SameCycle r) = univ.image (cycleCoord π r) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => exists_cycleCoord_eq π h, fun ⟨i, hi⟩ => hi ▸ sameCycle_cycleCoord π r i⟩
  rw [himg, sum_image fun i _ j _ h => cycleCoord_injective π r h]

open scoped Classical in
theorem sum_ite_sameCycle_one (r : V) :
    ∑ v, (if π.SameCycle v r then (1 : ℝ) else 0) = minimalPeriod π r := by
  have h := sum_ite_sameCycle π r (fun _ => (1 : ℝ))
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  rw [← h]
  exact sum_congr rfl fun v _ => by
    by_cases hv : π.SameCycle v r
    · rw [ite_eq_left hv, ite_eq_left hv.symm]
    · rw [ite_eq_right hv, ite_eq_right fun h' => hv h'.symm]

open scoped Classical in
theorem sum_eq_sum_cycle_div (g : V → ℝ) :
    ∑ v, g v = ∑ r, (∑ v, if π.SameCycle r v then g v else 0) / (minimalPeriod π r : ℝ) := by
  have e1 : ∀ r, (∑ v, if π.SameCycle r v then g v else 0) / (minimalPeriod π r : ℝ) =
      ∑ v, if π.SameCycle r v then g v / (minimalPeriod π v : ℝ) else 0 := by
    intro r
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : π.SameCycle r v
    · rw [ite_eq_left h, ite_eq_left h, minimalPeriod_eq_of_sameCycle π h]
    · rw [ite_eq_right h, ite_eq_right h, zero_div]
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have e2 : ∀ r, (if π.SameCycle r v then g v / (minimalPeriod π v : ℝ) else 0) =
      g v / (minimalPeriod π v : ℝ) * (if π.SameCycle r v then 1 else 0) := by
    intro r
    split_ifs <;> ring
  simp only [e2]
  rw [← mul_sum, sum_ite_sameCycle_one]
  have : (minimalPeriod π v : ℝ) ≠ 0 := by exact_mod_cast (minimalPeriod_perm_pos π v).ne'
  field_simp

def cycleRep (v : V) : V :=
  Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid π) v)

omit [Fintype V] in
theorem sameCycle_cycleRep (v : V) : π.SameCycle (cycleRep π v) v :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid π) v))

omit [Fintype V] in
theorem cycleRep_eq {v v' : V} (h : π.SameCycle v v') : cycleRep π v = cycleRep π v' := by
  unfold cycleRep
  rw [Quotient.sound (s := Equiv.Perm.SameCycle.setoid π) h]

omit [Fintype V] in
theorem cycleRep_cycleRep (v : V) : cycleRep π (cycleRep π v) = cycleRep π v :=
  cycleRep_eq π (sameCycle_cycleRep π v)

omit [Fintype V] in
theorem cycleRep_apply (v : V) : cycleRep π (π v) = cycleRep π v :=
  (cycleRep_eq π (Equiv.Perm.SameCycle.refl _ _).apply_right).symm

open scoped Classical in
theorem sum_sameCycle_eq (F : V → V → ℝ) :
    ∑ v, ∑ v', (if π.SameCycle v v' then F v v' else 0) =
      ∑ r, (∑ i, ∑ j, F (cycleCoord π (cycleRep π r) i) (cycleCoord π (cycleRep π r) j)) /
        (minimalPeriod π r : ℝ) := by
  rw [sum_eq_sum_cycle_div π]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  set r' := cycleRep π r
  have hr : ∀ v, π.SameCycle r v ↔ π.SameCycle r' v := fun v =>
    ⟨fun h => (sameCycle_cycleRep π r).trans h, fun h => (sameCycle_cycleRep π r).symm.trans h⟩
  have e1 : ∀ v, (if π.SameCycle r v then ∑ v', (if π.SameCycle v v' then F v v' else 0)
      else 0) = if π.SameCycle r' v then ∑ v', (if π.SameCycle r' v' then F v v' else 0)
      else 0 := by
    intro v
    by_cases h : π.SameCycle r v
    · rw [ite_eq_left h, ite_eq_left ((hr v).mp h)]
      refine sum_congr rfl fun v' _ => ?_
      have hv : π.SameCycle v v' ↔ π.SameCycle r' v' :=
        ⟨fun h' => ((hr v).mp h).trans h', fun h' => ((hr v).mp h).symm.trans h'⟩
      by_cases h' : π.SameCycle v v'
      · rw [ite_eq_left h', ite_eq_left (hv.mp h')]
      · rw [ite_eq_right h', ite_eq_right fun h'' => h' (hv.mpr h'')]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hr v).mpr h')]
  simp only [e1]
  rw [sum_ite_sameCycle π r']
  exact sum_congr rfl fun i _ => sum_ite_sameCycle π r' _

end B0144
