module

public import B0198.Arithmetic.Doubling
import Mathlib.GroupTheory.FiniteAbelian.Basic

public section

namespace B0198.Arithmetic

open AddSubgroup

variable {G : Type*} [AddCommGroup G] (d n : G →+ G)

theorem doubling_ker_equiv (hs : ∀ x, d x + n x = 2 • x) :
    Nonempty ((nsmulAddMonoidHom (α := d.ker) 2).ker ≃ ↥(d.ker ⊓ n.ker)) := by
  have he (x : d.ker) : 2 • x = 0 ↔ (x : G) ∈ n.ker := by
    have h := hs x
    rw [AddMonoidHom.mem_ker.mp x.property, zero_add] at h
    rw [AddMonoidHom.mem_ker, h]
    exact ⟨fun hx => congrArg (fun y : d.ker => (y : G)) hx,
      fun hx => Subtype.ext hx⟩
  exact ⟨{
    toFun := fun x => ⟨x.val.val, x.val.property, (he x.val).mp x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩, (he _).mpr x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }⟩

theorem homologyOrder_index_doubling (hn : n.range ≤ d.ker)
    (hs : ∀ x, d x + n x = 2 • x) :
    (d.ker ⊔ n.ker).index * homologyOrder d n =
      (nsmulAddMonoidHom (α := d.ker) 2).range.index := by
  have he : d.ker.map n = d.ker.map (nsmulAddMonoidHom 2) := by
    have h (x : G) (hx : x ∈ d.ker) : n x = 2 • x := by
      simpa only [AddMonoidHom.mem_ker.mp hx, zero_add] using hs x
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (h y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, h y hy⟩
  have e := relIndex_mul_relIndex (d.ker.map n) n.range d.ker (d.ker.map_le_range n) hn
  have hi := index_comap (d.ker.map n) n
  rw [comap_map_eq] at hi
  rw [← hi, he] at e
  rw [homologyOrder, e, relIndex, addSubgroupOf_map_nsmulAddMonoidHom_eq_range]

theorem homologyOrder_mul_index [Module.Finite ℤ G] (hn : n.range ≤ d.ker)
    (hs : ∀ x, d x + n x = 2 • x) :
    (d.ker ⊔ n.ker).index * homologyOrder d n =
      Nat.card ↥(d.ker ⊓ n.ker) * 2 ^ Module.finrank ℤ d.ker := by
  have : Module.Finite ℤ d.ker := inferInstanceAs (Module.Finite ℤ d.ker.toIntSubmodule)
  obtain ⟨u⟩ := doubling_ker_equiv d n hs
  rw [homologyOrder_index_doubling d n hn hs, index_doubling, Nat.card_congr u]

theorem herbrandQuotientRank : Statements.HerbrandQuotientRank := by
  intro G _ _ d n hn hd hs
  have e := homologyOrder_mul_index d n hn hs
  have e' := homologyOrder_mul_index n d hd (fun x => (add_comm _ _).trans (hs x))
  rw [sup_comm, inf_comm] at e'
  have : Module.Finite ℤ d.ker := inferInstanceAs (Module.Finite ℤ d.ker.toIntSubmodule)
  have := doubling_ker_finite d.ker
  obtain ⟨u⟩ := doubling_ker_equiv d n hs
  have : Finite ↥(d.ker ⊓ n.ker) := Finite.of_equiv _ u
  have hp : 0 < (d.ker ⊔ n.ker).index * homologyOrder d n := by
    rw [e]
    exact Nat.mul_pos Nat.card_pos (by positivity)
  have hp' : 0 < (d.ker ⊔ n.ker).index * homologyOrder n d := by
    rw [e']
    exact Nat.mul_pos Nat.card_pos (by positivity)
  refine ⟨Nat.pos_of_mul_pos_left hp, Nat.pos_of_mul_pos_left hp', ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hp)
  rw [← mul_assoc, ← mul_assoc, e, e', mul_right_comm]

end B0198.Arithmetic
