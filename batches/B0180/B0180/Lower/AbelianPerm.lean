module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0180

open Finset Equiv

theorem mul_comm_of_mem_closure {G : Type*} [Group G] {k : Set G} (hk : k.Pairwise Commute)
    {a b : G} (ha : a ∈ Subgroup.closure k) (hb : b ∈ Subgroup.closure k) : a * b = b * a := by
  have h := (Subgroup.isMulCommutative_closure hk).is_comm.comm
    (⟨a, ha⟩ : Subgroup.closure k) ⟨b, hb⟩
  exact congrArg Subtype.val h

theorem card_le_two_pow_of_commute {Ω : Type*} [Fintype Ω] (G : Subgroup (Perm Ω))
    (hG : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) : Nat.card G ≤ 2 ^ Fintype.card Ω := by
  classical
  let Q := MulAction.orbitRel.Quotient G Ω
  have : Fintype Q := Fintype.ofFinite Q
  let f : G → (ω : Q) → MulAction.orbit G ω.out := fun g ω =>
    ⟨g • ω.out, MulAction.mem_orbit _ g⟩
  have hf : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let ω : Q := Quotient.mk'' x
    have hx : ω.out ∈ MulAction.orbit G x := by
      have := Quotient.mk_out (s := MulAction.orbitRel G Ω) x
      exact this
    obtain ⟨c, hc⟩ := hx
    have h1 : g • ω.out = h • ω.out := congrArg Subtype.val (congrFun hgh ω)
    have hgc := hG g g.2 c c.2
    have hhc := hG h h.2 c c.2
    have ex : x = (c⁻¹ : G) • ω.out := by rw [← hc, inv_smul_smul]
    have e1 : (g : Perm Ω) x = (c⁻¹ : G) • (g • ω.out) := by
      rw [ex]
      change ((g : Perm Ω) * (c : Perm Ω)⁻¹) _ = ((c : Perm Ω)⁻¹ * (g : Perm Ω)) _
      congr 1
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hgc, ← mul_assoc, inv_mul_cancel, one_mul]
    have e2 : (h : Perm Ω) x = (c⁻¹ : G) • (h • ω.out) := by
      rw [ex]
      change ((h : Perm Ω) * (c : Perm Ω)⁻¹) _ = ((c : Perm Ω)⁻¹ * (h : Perm Ω)) _
      congr 1
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hhc, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [e1, e2, h1]
  calc Nat.card G ≤ Nat.card ((ω : Q) → MulAction.orbit G ω.out) :=
        Nat.card_le_card_of_injective f hf
    _ = ∏ ω : Q, Fintype.card (MulAction.orbit G ω.out) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    _ ≤ ∏ ω : Q, 2 ^ Fintype.card (MulAction.orbit G ω.out) :=
        prod_le_prod fun ω _ => (Nat.lt_two_pow_self).le
    _ = 2 ^ ∑ ω : Q, Fintype.card (MulAction.orbit G ω.out) := prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ Fintype.card Ω := by
        rw [← Fintype.card_sigma, Fintype.card_congr (MulAction.selfEquivSigmaOrbits G Ω).symm]

end B0180
