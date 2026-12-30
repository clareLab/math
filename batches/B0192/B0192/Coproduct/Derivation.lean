module

public import B0192.Coproduct.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace B0192.AmalgamatedProduct

universe u

variable {S : Type*} [Ring S]

def commutatorHom (w : S) : S →+* TrivSqZeroExt S S where
  toFun x := (x, x * w - w * x)
  map_zero' := TrivSqZeroExt.ext rfl (by simp)
  map_one' := TrivSqZeroExt.ext rfl (by simp)
  map_add' x y := TrivSqZeroExt.ext rfl (by
    change (x + y) * w - w * (x + y) = (x * w - w * x) + (y * w - w * y)
    rw [add_mul, mul_add]
    abel)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    change x * y * w - w * (x * y) = x * (y * w - w * y) + (x * w - w * x) * y
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
    abel)

variable {E A B : Type u} [Ring E] [Ring A] [Ring B] {f : E →+* A} {g : E →+* B}

theorem exists_derivation (p : AmalgamatedProduct f g →+* S) (w : S)
    (hw : ∀ a : E, w * p (inl f g (f a)) = p (inl f g (f a)) * w) :
    ∃ δ : AmalgamatedProduct f g →+ S,
      (∀ a b, δ (a * b) = δ a * p b + p a * δ b) ∧ (∀ a, δ (inl f g a) = 0) ∧
        ∀ b, δ (inr f g b) = p (inr f g b) * w - w * p (inr f g b) := by
  let l := (TrivSqZeroExt.inlHom S S).comp (p.comp (inl f g))
  let r := (commutatorHom w).comp (p.comp (inr f g))
  have he (a : E) : l (f a) = r (g a) := by
    change TrivSqZeroExt.inl (p (inl f g (f a))) = commutatorHom w (p (inr f g (g a)))
    rw [← inl_apply_eq]
    exact TrivSqZeroExt.ext rfl (sub_eq_zero.mpr (hw a).symm).symm
  let q := lift l r he
  have hf (x : AmalgamatedProduct f g) : (q x).fst = p x := by
    induction x using induction with
    | inl a => rw [show q = lift l r he from rfl, lift_inl]; rfl
    | inr b => rw [show q = lift l r he from rfl, lift_inr]; rfl
    | add x y hx hy => rw [map_add, TrivSqZeroExt.fst_add, hx, hy, map_add]
    | mul x y hx hy => rw [map_mul, TrivSqZeroExt.fst_mul, hx, hy, map_mul]
  let δ : AmalgamatedProduct f g →+ S := AddMonoidHom.mk' (fun x => (q x).snd)
    fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
  refine ⟨δ, fun a b => ?_, fun a => ?_, fun b => ?_⟩
  · change (q (a * b)).snd = (q a).snd * p b + p a * (q b).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf, add_comm]
    rfl
  · change (lift l r he (inl f g a)).snd = _
    rw [lift_inl]
    rfl
  · change (lift l r he (inr f g b)).snd = _
    rw [lift_inr]
    rfl

end B0192.AmalgamatedProduct
