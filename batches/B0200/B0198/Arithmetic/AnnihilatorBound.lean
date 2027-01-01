module

public import B0198.Arithmetic.RelationCharacter
import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace B0198.Arithmetic

open Subgroup

variable {G : Type*} [CommGroup G]

theorem binary_character_bound (H : Subgroup G) (hh : H.index ≠ 0) :
    Nat.card {f : G →* Multiplicative (ZMod 2) // H ≤ f.ker} ≤ H.index := by
  let B := Multiplicative (ZMod 2)
  let e : B →* ℂ :=
    { toFun := fun x => signValue x.toAdd
      map_one' := by simp [signValue]
      map_mul' := fun x y => signValue_add x.toAdd y.toAdd }
  have he : Function.Injective e := signValue_injective.comp Multiplicative.toAdd.injective
  let Q := G ⧸ H
  let A := {f : G →* B // H ≤ f.ker}
  let l (f : A) : Q →* B := QuotientGroup.lift H f.val f.property
  have hi : Function.Injective (fun f => e.comp (l f)) := by
    intro f g h
    apply Subtype.ext
    apply MonoidHom.ext
    exact fun x => he (DFunLike.congr_fun h (QuotientGroup.mk x))
  have : Finite Q := Nat.finite_of_card_ne_zero hh
  have : Finite (Q →* B) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite A := Finite.of_injective l (fun f g h => hi (congrArg (e.comp ·) h))
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite A
  have ht := ((linearIndependent_monoidHom Q ℂ).comp _ hi).fintype_card_le_finrank
  change Nat.card A ≤ Nat.card Q
  simpa only [Nat.card_eq_fintype_card, Module.finrank_pi] using ht

theorem character_index_bound (A B D U : Subgroup G) (h : A ⊔ B = ⊤)
    (hd : D ≤ A ⊓ B) (hu : A ⊓ U ≤ D) (hn : (A ⊓ B).index ≠ 0)
    (hb : (A ⊓ B).index ≤ D.relIndex U ^ 2) :
    (A ⊔ U).index ≤ D.relIndex (B ⊓ U) := by
  have hA : A.index ≠ 0 := ne_zero_of_dvd_ne_zero hn (index_dvd_of_le inf_le_left)
  have hB : B.index ≠ 0 := ne_zero_of_dvd_ne_zero hn (index_dvd_of_le inf_le_right)
  have hm := index_inf (H := B) (K := A)
  rw [← relIndex_sup_right A B, h, relIndex_top_right, inf_comm] at hm
  have he := relIndex_mul_index (show A ≤ A ⊔ U from le_sup_left)
  have ht : A ⊓ U = D ⊓ U := le_antisymm (le_inf hu inf_le_right)
    (inf_le_inf_right _ (hd.trans inf_le_left))
  rw [relIndex_sup_left, ← inf_relIndex_right A U, ht, inf_relIndex_right] at he
  have hp := Nat.pos_of_ne_zero hA
  rw [← he] at hp
  have hv := relIndex_inf_mul_relIndex D B U
  rw [inf_of_le_left (hd.trans inf_le_right)] at hv
  have hk : B.relIndex U ≤ B.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hB) (relIndex_dvd_index_of_normal _ _)
  have hl : D.relIndex U ≤ D.relIndex (B ⊓ U) * B.index :=
    hv.ge.trans (Nat.mul_le_mul_left _ hk)
  rw [hm, ← he, mul_left_comm, sq] at hb
  have hc := Nat.le_of_mul_le_mul_left hb (Nat.pos_of_mul_pos_right hp)
  exact Nat.le_of_mul_le_mul_left ((hc.trans hl).trans_eq (mul_comm _ _)) (Nat.pos_of_ne_zero hB)

end B0198.Arithmetic
