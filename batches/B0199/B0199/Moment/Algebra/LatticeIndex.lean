module

public import B0199.Moment.Algebra.Coefficients
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem mem_unitBall {x : SpaceP p n} : x ∈ unitBall p n ↔ ∀ i, ‖x i‖ ≤ 1 := by
  simp [unitBall, AddSubgroup.mem_pi, PadicInt.mem_subring_iff]

noncomputable def coordReduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    unitBall p n →+ (Fin n → ZMod p) where
  toFun b := fun i => PadicInt.toZMod
    (Padic.lift ((b : SpaceP p n) i) (mem_unitBall.mp b.2 i))
  map_zero' := by
    funext i
    rw [Pi.zero_apply, ← map_zero (PadicInt.toZMod (p := p))]
    congr 1
  map_add' a b := by
    funext i
    rw [Pi.add_apply, ← map_add]
    congr 1

theorem coordReduction_surjective : Function.Surjective (coordReduction p n) := by
  intro a
  refine ⟨⟨fun i => (((a i).val : ℤ_[p]) : ℚ_[p]), ?_⟩, ?_⟩
  · rw [mem_unitBall]
    intro i
    exact (((a i).val : ℤ_[p])).2
  · funext i
    change PadicInt.toZMod (((a i).val : ℤ_[p])) = a i
    rw [map_natCast, ZMod.natCast_zmod_val]

theorem mem_ker_coordReduction (b : unitBall p n) :
    b ∈ (coordReduction p n).ker ↔
      ∃ c ∈ unitBall p n, (p : ℚ_[p]) • c = (b : SpaceP p n) := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have hi : ∀ i, ∃ c : ℤ_[p], (b : SpaceP p n) i = (p : ℚ_[p]) * (c : ℚ_[p]) := by
      intro i
      have h0 : Padic.lift ((b : SpaceP p n) i) (mem_unitBall.mp b.2 i) ∈
          RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := congrFun h i
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at h0
      obtain ⟨c, hc⟩ := h0
      refine ⟨c, ?_⟩
      have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hc
      simpa using this
    choose c hc using hi
    refine ⟨fun i => (c i : ℚ_[p]), ?_, ?_⟩
    · rw [mem_unitBall]
      intro i
      exact (c i).2
    · funext i
      rw [Pi.smul_apply, smul_eq_mul, hc i]
  · rintro ⟨c, hc, hbc⟩
    funext i
    have hci := mem_unitBall.mp hc i
    have h0 : Padic.lift ((b : SpaceP p n) i) (mem_unitBall.mp b.2 i) ∈
        RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      refine ⟨Padic.lift (c i) hci, ?_⟩
      apply Subtype.ext
      change (b : SpaceP p n) i = (p : ℚ_[p]) * c i
      rw [← hbc, Pi.smul_apply, smul_eq_mul]
    exact h0

noncomputable def scalarOp (p : ℕ) [Fact p.Prime] (n : ℕ) : Module.End ℚ_[p] (SpaceP p n) :=
  (p : ℚ_[p]) • 1

theorem relIndex_unitBall :
    ((unitBall p n).map (scalarOp p n).toAddMonoidHom).relIndex (unitBall p n) = p ^ n := by
  have hk : ((unitBall p n).map (scalarOp p n).toAddMonoidHom).addSubgroupOf (unitBall p n) =
      (coordReduction p n).ker := by
    ext b
    rw [AddSubgroup.mem_addSubgroupOf, mem_ker_coordReduction, AddSubgroup.mem_map]
    constructor
    · rintro ⟨c, hc, e⟩
      refine ⟨c, hc, ?_⟩
      rw [← e]
      simp [scalarOp]
    · rintro ⟨c, hc, e⟩
      refine ⟨c, hc, ?_⟩
      rw [← e]
      simp [scalarOp]
  rw [AddSubgroup.relIndex, hk, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr coordReduction_surjective, AddSubgroup.card_top,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

variable {Z : Module.End ℚ_[p] (SpaceP p n)} {T : AddSubgroup (SpaceP p n)}

theorem lam_pow_injective (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (k : ℕ) :
    Function.Injective ((Z - 1) ^ k).toAddMonoidHom := by
  intro x y h
  have := congrArg (lamInv Z ^ k) h
  simp only [LinearMap.toAddMonoidHom_coe] at this
  rwa [lamInv_pow_apply hZ, lamInv_pow_apply hZ] at this

theorem lamPowSet_succ_eq (k : ℕ) :
    lamPowSet Z T (k + 1) = (lamPowSet Z T 1).map ((Z - 1) ^ k).toAddMonoidHom := by
  rw [lamPowSet, lamPowSet, AddSubgroup.map_map]
  congr 1

theorem relIndex_lamPowSet_succ (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (k : ℕ) :
    (lamPowSet Z T (k + 1)).relIndex (lamPowSet Z T k) = (lamPowSet Z T 1).relIndex T := by
  rw [lamPowSet_succ_eq, show lamPowSet Z T k = T.map ((Z - 1) ^ k).toAddMonoidHom from rfl,
    AddSubgroup.relIndex_map_map_of_injective _ _ (lam_pow_injective hZ k)]

theorem relIndex_lamPowSet (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    (k : ℕ) : (lamPowSet Z T k).relIndex T = ((lamPowSet Z T 1).relIndex T) ^ k := by
  induction k with
  | zero => rw [lamPowSet_zero, AddSubgroup.relIndex_self, pow_zero]
  | succ k ih =>
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (lamPowSet_mono hT (Nat.le_succ k))
      (lamPowSet_le hT k), relIndex_lamPowSet_succ hZ, ih, pow_succ']

theorem lamPowSet_pred_eq (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T) :
    lamPowSet Z T (p - 1) = T.map (scalarOp p n).toAddMonoidHom := by
  have e : ((Z - 1) ^ (p - 1)).toAddMonoidHom =
      (scalarOp p n).toAddMonoidHom.comp (unitPart Z).toAddMonoidHom := by
    ext x
    simp [lam_pow_eq_smul_unitPart Z, scalarOp]
  rw [lamPowSet, e, ← AddSubgroup.map_map, map_unitPart hZ hT]

theorem relIndex_scalar (hT : IsZStableLattice Z T) :
    (T.map (scalarOp p n).toAddMonoidHom).relIndex T = p ^ n := by
  obtain ⟨⟨e, he⟩, _⟩ := hT
  have hc : (scalarOp p n).toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom =
      e.toLinearMap.toAddMonoidHom.comp (scalarOp p n).toAddMonoidHom := by
    ext x
    simp [scalarOp]
  rw [he, AddSubgroup.map_map, hc, ← AddSubgroup.map_map,
    AddSubgroup.relIndex_map_map_of_injective _ _ e.injective, relIndex_unitBall]

theorem eq_prime_pow_of_pow_eq {c m k : ℕ} (hk : 0 < k) (h : c ^ k = p ^ m) :
    ∃ a, c = p ^ a ∧ a * k = m := by
  have hd : c ∣ p ^ m := h ▸ dvd_pow_self c hk.ne'
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  refine ⟨a, rfl, ?_⟩
  rw [← pow_mul] at h
  exact Nat.pow_right_injective hp.out.two_le h

theorem operatorCoefficients : OperatorCoefficients := by
  intro p hp' n Z T hZ hT
  have hc1 : ((lamPowSet Z T 1).relIndex T) ^ (p - 1) = p ^ n := by
    rw [← relIndex_lamPowSet hZ hT, lamPowSet_pred_eq hZ hT, relIndex_scalar hT]
  obtain ⟨a, ha, han⟩ := eq_prime_pow_of_pow_eq (Nat.sub_pos_of_lt hp'.out.one_lt) hc1
  refine ⟨map_Z hZ hT, bijective_lam hZ, ⟨unitPart Z, map_unitPart hZ hT, bijective_unitPart hZ,
    commute_unitPart Z, lam_pow_eq_smul_unitPart Z⟩, ⟨a, by rw [← han, mul_comm]⟩, fun k => ?_⟩
  rw [← AddSubgroup.index_eq_card, lamPow, ← AddSubgroup.relIndex, relIndex_lamPowSet hZ hT, ha,
    ← pow_mul, ← han, ← mul_assoc, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp'.out.one_lt),
    mul_comm a k]

end B0199.Moment.Algebra
