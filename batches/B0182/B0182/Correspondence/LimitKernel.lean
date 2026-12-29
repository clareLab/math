module

public import B0182.BoundedGroup.Primary
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.Finite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0182

open Filter

variable {Λ : Type*} [AddCommGroup Λ] {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
  (L : ∀ j, Λ →+ G j) (F : Ultrafilter ℕ)

def limitKernel : AddSubgroup Λ where
  carrier := {x | ∀ᶠ j in F, L j x = 0}
  zero_mem' := Eventually.of_forall fun j => map_zero _
  add_mem' {x y} hx hy := (hx.and hy).mono fun j h => by rw [map_add, h.1, h.2, zero_add]
  neg_mem' {x} hx := hx.mono fun j h => by rw [map_neg, h, neg_zero]

theorem limitKernel_mk_eq_iff (x y : Λ) :
    QuotientAddGroup.mk' (limitKernel L F) x = QuotientAddGroup.mk' (limitKernel L F) y ↔
      ∀ᶠ j in F, L j x = L j y := by
  rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change (∀ᶠ j in F, L j (x - y) = 0) ↔ _
  simp only [map_sub, sub_eq_zero]

theorem limitKernel_quotient_torsion {m : ℕ} (ht : ∀ x : Λ, m • x = 0)
    (x : Λ ⧸ limitKernel L F) : m • x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (limitKernel L F) x
  rw [← map_nsmul, ht, map_zero]

theorem eventually_primary_limitKernel {p : ℕ} {x : Λ}
    (hx : QuotientAddGroup.mk' (limitKernel L F) x ∈
      Statements.primary (Λ ⧸ limitKernel L F) p) :
    ∀ᶠ j in F, L j x ∈ Statements.primary (G j) p := by
  obtain ⟨n, hn⟩ := hx
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hn
  change ∀ᶠ j in F, L j (p ^ n • x) = 0 at hn
  exact hn.mono fun j hj => ⟨n, (map_nsmul _ _ _).symm.trans hj⟩

variable [∀ j, Finite (G j)]

theorem finite_image_primary_limitKernel {p a C : ℕ}
    (h : ∀ j, Nat.card ((a • ·) '' Statements.primary (G j) p) ≤ C) :
    ((a • ·) '' Statements.primary (Λ ⧸ limitKernel L F) p).Finite := by
  classical
  by_contra hinf
  let S := (a • ·) '' Statements.primary (Λ ⧸ limitKernel L F) p
  have : Infinite S := Set.infinite_coe_iff.mpr hinf
  let e : Fin (C + 1) → S := fun i => Infinite.natEmbedding S i.val
  have he : Function.Injective e := fun _ _ h => Fin.ext ((Infinite.natEmbedding S).injective h)
  let q := QuotientAddGroup.mk' (limitKernel L F)
  have hl (i : Fin (C + 1)) : ∃ x : Λ,
      q x ∈ Statements.primary (Λ ⧸ limitKernel L F) p ∧ q (a • x) = (e i).val := by
    obtain ⟨y, hy, hye⟩ := (e i).property
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (limitKernel L F) y
    exact ⟨x, hy, (map_nsmul q a x).trans hye⟩
  choose x hx hxe using hl
  have h1 : ∀ᶠ j in F, ∀ i, L j (x i) ∈ Statements.primary (G j) p :=
    eventually_all.2 fun i => eventually_primary_limitKernel L F (hx i)
  have h2 : ∀ᶠ j in F, ∀ i i', L j (a • x i) = L j (a • x i') → i = i' := by
    refine eventually_all.2 fun i => eventually_all.2 fun i' => Ultrafilter.eventually_imp.2 ?_
    intro hij
    have hq := (limitKernel_mk_eq_iff L F _ _).2 hij
    have hie := he (Subtype.ext ((hxe i).symm.trans (hq.trans (hxe i'))))
    exact Eventually.of_forall fun _ => hie
  obtain ⟨j, hj, hj'⟩ := (h1.and h2).exists
  let f : Fin (C + 1) → ((a • ·) '' Statements.primary (G j) p) :=
    fun i => ⟨L j (a • x i), L j (x i), hj i, (map_nsmul _ _ _).symm⟩
  have hle := (Nat.card_le_card_of_injective f (fun i i' heq =>
    hj' i i' (congrArg Subtype.val heq))).trans (h j)
  simp at hle

end B0182
