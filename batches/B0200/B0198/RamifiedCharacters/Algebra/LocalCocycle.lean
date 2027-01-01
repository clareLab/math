module

public import B0198.RamifiedCharacters.Algebra.SignedCoboundary
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V)

theorem local_cup_differential (a : SignedTranslation G) (L : AddSubgroup V)
    (hL : Isotropic q L) (X c : G → Coefficients V)
    (hc : ∀ g h, c (g * h) = c g + a.act g (c h))
    (hx : ∀ g, coefficientsIn L (X g - c g)) (hd : ∀ g h, Defect L (a.diff X g h))
    (g h t : G) :
    let B := fun u v => top q (X u - c u) (a.act u (X v))
    B h t - B (g * h) t + B g (h * t) - B g h =
      top q (a.diff X g h) (a.act (g * h) (X t)) := by
  have ht := ((hd h t).signed (a.s g)).translate_mem (a.i g)
  have he := top_orthogonal q hL (hx g) ht.coefficients
  change top q (X g - c g) (a.act g (a.diff X h t)) = 0 at he
  rw [SignedTranslation.diff, a.act_sub, a.act_add, ← a.act_mul,
    top_sub_right, top_add_right] at he
  have hf := signed_translation_invariance q a g (X h - c h) (a.act h (X t))
  rw [← a.act_mul, a.act_sub, top_sub_left] at hf
  dsimp only
  rw [hc g h, top_sub_left q (X (g * h)), top_add_left q (c g), SignedTranslation.diff,
    top_sub_left q (X g + _), top_add_left q (X g)]
  rw [top_sub_left q (X g) (c g) (a.act (g * h) (X t))] at he
  linear_combination -he - hf

theorem local_cocycle : Statements.LocalCocycle := by
  intro G V _ _ q a L hL X c α hc hx hd ha z g h t
  have h₁ := local_cup_differential q a L hL X c hc hx hd g h t
  have h₂ := signed_coboundary q a L hL X α hd ha g h t
  dsimp only [z, localCochain]
  linear_combination h₂ - h₁

end B0198.RamifiedCharacters
