module

public import B0192.Coproduct.HNN
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace B0192.RingHNNExtension

universe u

variable {E D : Type u} [Ring E] [Ring D] {f g : E →+* D} {S : Type*} [Ring S]

theorem exists_derivation (p : RingHNNExtension f g →+* S) (w : S)
    (hw : ∀ a : E, w * p (of f g (f a)) = p (of f g (f a)) * w) :
    ∃ δ : RingHNNExtension f g →+ S,
      (∀ a b, δ (a * b) = δ a * p b + p a * δ b) ∧ (∀ a, δ (of f g a) = 0) ∧
        δ (t f g) = p (t f g) * w ∧ δ (tInv f g) = -(w * p (tInv f g)) := by
  let l := (TrivSqZeroExt.inlHom S S).comp (p.comp (of f g))
  let x := p (t f g)
  let y := p (tInv f g)
  have hxy : x * y = 1 := by unfold x y; rw [← map_mul, t_mul_tInv, map_one]
  have hyx : y * x = 1 := by unfold x y; rw [← map_mul, tInv_mul_t, map_one]
  let a : TrivSqZeroExt S S := (x, x * w)
  let b : TrivSqZeroExt S S := (y, -(w * y))
  have hab : a * b = 1 := by
    refine TrivSqZeroExt.ext hxy ?_
    change x * -(w * y) + x * w * y = 0
    rw [mul_neg, mul_assoc, neg_add_cancel]
  have hba : b * a = 1 := by
    refine TrivSqZeroExt.ext hyx ?_
    change y * (x * w) + -(w * y) * x = 0
    rw [← mul_assoc, hyx, one_mul, neg_mul, mul_assoc, hyx, mul_one, add_neg_cancel]
  have he (c : E) : a * l (f c) = l (g c) * a := by
    have hc : x * p (of f g (f c)) = p (of f g (g c)) * x := by
      unfold x
      rw [← map_mul, ← map_mul, t_mul_of]
    refine TrivSqZeroExt.ext hc ?_
    change x * 0 + x * w * p (of f g (f c)) = p (of f g (g c)) * (x * w) + 0 * x
    rw [mul_zero, zero_add, zero_mul, add_zero, mul_assoc, hw, ← mul_assoc, hc, mul_assoc]
  let q := lift l a b hab hba he
  have hf (z : RingHNNExtension f g) : (q z).fst = p z := by
    induction z using induction with
    | of c => unfold q; rw [lift_of]; rfl
    | t => unfold q; rw [lift_t]; rfl
    | tInv => unfold q; rw [lift_tInv]; rfl
    | add z z' hz hz' => rw [map_add, TrivSqZeroExt.fst_add, hz, hz', map_add]
    | mul z z' hz hz' => rw [map_mul, TrivSqZeroExt.fst_mul, hz, hz', map_mul]
  let δ : RingHNNExtension f g →+ S := AddMonoidHom.mk' (fun z => (q z).snd)
    fun z z' => by rw [map_add, TrivSqZeroExt.snd_add]
  refine ⟨δ, fun z z' => ?_, fun c => ?_, ?_, ?_⟩
  · change (q (z * z')).snd = (q z).snd * p z' + p z * (q z').snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf, add_comm]
    rfl
  · change (lift l a b hab hba he (of f g c)).snd = _
    rw [lift_of]
    rfl
  · change (lift l a b hab hba he (t f g)).snd = _
    rw [lift_t]
    rfl
  · change (lift l a b hab hba he (tInv f g)).snd = _
    rw [lift_tInv]
    rfl

end B0192.RingHNNExtension
