module

public import B0198.RamifiedCharacters.Algebra.LocalReplacement
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V)

theorem cochain_sign (i j : Bits) (b : Bool) (x y p : Coefficients V) (α : R) :
    cochain q i j (sign b x) (sign b y) (sign b p) α = cochain q i j x y p α := by
  cases b
  · rfl
  simp only [sign, ite_true, cochain, translate_neg, ← neg_add, contraction, pair, correction,
    central, Prod.fst_neg, Prod.snd_neg, q.neg_left, q.neg_right, q.quadratic_neg, neg_neg]

theorem cochain_centre (i j : Bits) (x y p : Coefficients V) {α β : R}
    (h : 2 * α = 2 * β) : cochain q i j x y p α = cochain q i j x y p β := by
  unfold cochain central
  grind

theorem signed_coboundary (a : SignedTranslation G) (L : AddSubgroup V) (hL : Isotropic q L)
    (X : G → Coefficients V) (α : G → R) (hd : ∀ g h, Defect L (a.diff X g h))
    (ha : ∀ g h, 2 * α (g * h) =
      2 * centre q (a.i h) (X g) (sign (a.s g) (X h)) (α g) (α h)) (g h t : G) :
    let H := fun u v => cochain q (a.i u) (a.i v) (X u) (sign (a.s u) (X v))
      (a.diff X u v) (α u)
    H h t - H (g * h) t + H g (h * t) - H g h =
      top q (a.diff X g h) (a.act (g * h) (X t)) := by
  have hm : X g + a.act g (X h) - a.diff X g h = X (g * h) := sub_sub_cancel _ _
  have hn : X h + a.act h (X t) - a.diff X h t = X (h * t) := sub_sub_cancel _ _
  have hp : a.diff X g h + a.diff X (g * h) t - a.act g (a.diff X h t) =
      a.diff X g (h * t) := by
    simp only [SignedTranslation.diff, a.act_sub, a.act_add, a.act_mul, mul_assoc]
    abel
  have e := coboundary q L hL (a.i g) (a.i h) (a.i t) (X g) (sign (a.s g) (X h))
    (sign (a.s (g * h)) (X t)) (a.diff X g h) (sign (a.s g) (a.diff X h t))
    (a.diff X (g * h) t) (α g) (α h) (hd g h) ((hd h t).signed _) (hd _ _)
  have he : sign (a.s g) (X h) + translate (a.i h) (sign (a.s (g * h)) (X t)) -
      sign (a.s g) (a.diff X h t) = sign (a.s g) (X (h * t)) := by
    rw [a.sign_mul, sign_xor, translate_sign, ← sign_sum, ← sign_sub]
    exact congrArg (sign (a.s g)) hn
  unfold SignedTranslation.act at hm hp
  rw [hm, he, hp, ← a.bits_mul, ← a.bits_mul, ← cochain_centre q _ _ _ _ _ (ha g h)] at e
  have hs : sign (a.s (g * h)) (X t) = sign (a.s g) (sign (a.s h) (X t)) := by
    rw [a.sign_mul, sign_xor]
  rw [hs, cochain_sign, ← hs] at e
  exact e

end B0198.RamifiedCharacters
