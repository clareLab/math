module

public import B0193.Statements.Main

public section

open scoped commutatorElement

namespace B0193

theorem derived_action : Statements.DerivedAction := by
  intro G _ _ _ N hN f hf h
  let C := (⁅(⊤ : Subgroup G), N⁆).topologicalClosure
  have : C.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' C
  let H := (q.comp f).eqLocus q
  have he (z : G) : z ∈ H ↔ f z * z⁻¹ ∈ C := by
    change q (f z) = q z ↔ _
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker]
    rw [show q.ker = C from QuotientGroup.ker_mk' C]
  have hc : IsClosed (H : Set G) := by
    have hh : (H : Set G) = (fun z => f z * z⁻¹) ⁻¹' C := Set.ext he
    rw [hh]
    exact (Subgroup.isClosed_topologicalClosure _).preimage (hf.mul continuous_id.inv)
  let d (x : G) := q (f x * x⁻¹)
  have hd (x y : G) : ⁅q x, d y⁆ = 1 := by
    unfold d
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (h y)))
  have hq (x : G) : q (f x) = q x * d x := by
    rw [commutatorElement_eq_one_iff_mul_comm.mp (hd x x)]
    unfold d
    rw [← map_mul, inv_mul_cancel_right]
  have hleft (x y : G) : ⁅q (f x), q y⁆ = ⁅q x, q y⁆ := by
    rw [hq x, commutatorElement_mul_left_eq_conj_mul,
      ← commutatorElement_inv, hd y x, inv_one, mul_one, mul_inv_cancel, one_mul]
  have hr : commutator G ≤ H := by
    rw [commutator_def]
    refine Subgroup.commutator_le.mpr fun x _ y _ => ?_
    change q (f ⁅x, y⁆) = q ⁅x, y⁆
    rw [map_commutatorElement f, map_commutatorElement q, map_commutatorElement q,
      hleft, ← commutatorElement_inv, hleft, commutatorElement_inv]
  exact fun z hz => (he z).mp (Subgroup.topologicalClosure_minimal _ hr hc hz)

end B0193
