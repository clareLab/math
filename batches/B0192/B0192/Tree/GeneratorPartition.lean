module

public import B0192.Tree.FreeFactor

@[expose] public section

namespace B0192

open FreeGroup (of)
open Monoid.Coprod

universe u

variable {ι : Type u} [DecidableEq ι] (a : ι)

theorem exists_generator_partition :
    ∃ e : Monoid.Coprod (FreeGroup (ULift.{u} Unit)) (FreeGroup {b : ι // b ≠ a}) ≃*
        FreeGroup ι,
      (∀ x, ∃ n : ℤ, e (inl x) = of a ^ n) ∧
        ∀ y, omitGenerator a (e (inr y)) = e (inr y) := by
  let A := FreeGroup (ULift.{u} Unit)
  let B := FreeGroup {b : ι // b ≠ a}
  let l := FreeGroup.lift fun _ : ULift.{u} Unit => of a
  let r := FreeGroup.lift fun b : {b : ι // b ≠ a} => of b.val
  let f : Monoid.Coprod A B →* FreeGroup ι := lift l r
  let s (b : ι) : Monoid.Coprod A B :=
    if h : b = a then inl (of (ULift.up ())) else inr (of ⟨b, h⟩)
  let g := FreeGroup.lift s
  have hg (b : ι) : g (of b) = s b := FreeGroup.lift_apply_of
  have hl (x : A) : f (inl x) = l x := rfl
  have hr (y : B) : f (inr y) = r y := rfl
  have hfg : f.comp g = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    change f (g (of b)) = of b
    rw [hg]
    unfold s
    split
    · next h => rw [hl, h]; exact FreeGroup.lift_apply_of
    · rw [hr]; exact FreeGroup.lift_apply_of
  have hgf : g.comp f = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · refine FreeGroup.ext_hom _ _ fun x => ?_
      change g (f (inl (of x))) = inl (of x)
      rw [hl, show l (of x) = of a from FreeGroup.lift_apply_of, hg]
      simp [s, Subsingleton.elim x (ULift.up ())]
    · refine FreeGroup.ext_hom _ _ fun y => ?_
      change g (f (inr (of y))) = inr (of y)
      rw [hr, show r (of y) = of y.val from FreeGroup.lift_apply_of, hg]
      simp [s, y.2]
  let e : Monoid.Coprod A B ≃* FreeGroup ι :=
    { f with invFun := g
             left_inv := fun x => DFunLike.congr_fun hgf x
             right_inv := fun x => DFunLike.congr_fun hfg x }
  refine ⟨e, fun x => ?_, fun y => ?_⟩
  · change ∃ n : ℤ, l x = of a ^ n
    induction x with
    | one => exact ⟨0, by rw [map_one, zpow_zero]⟩
    | of _ => exact ⟨1, by rw [zpow_one]; exact FreeGroup.lift_apply_of⟩
    | inv_of x h =>
      obtain ⟨n, hn⟩ := h
      exact ⟨-n, by rw [map_inv, hn, zpow_neg]⟩
    | mul x y hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [map_mul, hm, hn, zpow_add]⟩
  · have hh : (omitGenerator a).comp r = r := by
      refine FreeGroup.ext_hom _ _ fun b => ?_
      rw [MonoidHom.comp_apply, show r (of b) = of b.val from FreeGroup.lift_apply_of,
        omitGenerator_of, ite_eq_right b.2]
    exact DFunLike.congr_fun hh y

end B0192
