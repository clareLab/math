module

public import B0198.RamifiedCharacters.Algebra.SignedTranslation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V)
  {L : AddSubgroup V} {x y : Coefficients V}

theorem Defect.coefficients (hx : Defect L x) : coefficientsIn L x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

theorem Defect.signed (hx : Defect L x) (b : Bool) : Defect L (sign b x) := by
  cases b
  · exact hx
  rcases hx with ⟨hf, hy, hz, hd, ef, ey, ez⟩
  refine ⟨L.neg_mem hf, L.neg_mem hy, L.neg_mem hz, L.neg_mem hd, ?_, ?_, ?_⟩ <;>
    simp [sign, ← neg_add, ef, ey, ez]

theorem top_orthogonal (hL : Isotropic q L) (hx : coefficientsIn L x)
    (hy : coefficientsIn L y) : top q x y = 0 := by
  rcases hx with ⟨a, b, c, d⟩
  rcases hy with ⟨e, f, g, h⟩
  simp [top, pair, q.orthogonal hL d e, q.orthogonal hL c f, q.orthogonal hL h a,
    q.orthogonal hL g b, q.orthogonal hL d (L.add_mem f g), q.orthogonal hL h (L.add_mem b c)]

theorem local_replacement : Statements.LocalReplacement := by
  intro G V _ _ q a L hL X c E α hx hd he g h
  have hh := (he h).signed (a.s g)
  have ht : coefficientsIn L (a.act g (E h)) := (hh.translate_mem _).coefficients
  have hl := change_of_lifts q L hL (a.i g) (a.i h) (X g) (sign (a.s g) (X h))
    (a.diff X g h) (E g) (sign (a.s g) (E h)) (E (g * h)) (α g)
    (hd g h) (he g) hh (he _)
  have hm : X g + translate (a.i g) (sign (a.s g) (X h)) - a.diff X g h =
      X (g * h) := sub_sub_cancel _ _
  have hn : a.diff X g h - E g - translate (a.i g) (sign (a.s g) (E h)) + E (g * h) =
      a.diff (X - E) g h := by
    simp only [SignedTranslation.diff, Pi.sub_apply, a.act_sub]
    unfold SignedTranslation.act
    abel
  rw [hm, hn, pair_sign, ← sign_sub] at hl
  unfold localCochain
  rw [Pi.sub_apply, Pi.sub_apply, a.act_sub, sign_sub, sub_right_comm (X g) (E g),
    top_sub_left q _ (E g), top_sub_right, top_sub_right, top_orthogonal q hL (hx g) ht,
    top_orthogonal q hL (he g).coefficients ht]
  rw [sign_sub] at hl
  simp only [SignedTranslation.act] at *
  linear_combination -hl

end B0198.RamifiedCharacters
