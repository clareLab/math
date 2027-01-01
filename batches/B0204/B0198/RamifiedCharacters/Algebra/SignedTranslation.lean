module

public import B0198.RamifiedCharacters.Algebra.Coboundary
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V)

theorem translate_neg (i : Bits) (x : Coefficients V) :
    translate i (-x) = -translate i x := by
  simpa only [zero_sub, translate_zero] using translate_sub i 0 x

theorem translate_sign (i : Bits) (b : Bool) (x : Coefficients V) :
    translate i (sign b x) = sign b (translate i x) := by
  cases b
  · rfl
  exact translate_neg i x

theorem sign_sum (b : Bool) (x y : V) : sign b (x + y) = sign b x + sign b y := by
  cases b <;> simp [sign, add_comm]

theorem sign_sub (b : Bool) (x y : V) : sign b (x - y) = sign b x - sign b y := by
  cases b <;> simp [sign, neg_sub]
  abel

theorem sign_xor (b d : Bool) (x : V) : sign (b ^^ d) x = sign b (sign d x) := by
  cases b <;> cases d <;> simp [sign]

theorem SignedTranslation.act_add (a : SignedTranslation G) (g : G) (x y : Coefficients V) :
    a.act g (x + y) = a.act g x + a.act g y := by
  rw [act, sign_sum, translate_add]; rfl

theorem SignedTranslation.act_sub (a : SignedTranslation G) (g : G) (x y : Coefficients V) :
    a.act g (x - y) = a.act g x - a.act g y := by
  rw [act, sign_sub, translate_sub]; rfl

theorem SignedTranslation.act_mul (a : SignedTranslation G) (g h : G) (x : Coefficients V) :
    a.act (g * h) x = a.act g (a.act h x) := by
  simp only [act, a.bits_mul, a.sign_mul, sign_xor, translate_compose, ← translate_sign]

theorem top_add_left (x y z : Coefficients V) :
    top q (x + y) z = top q x z + top q y z := by
  simp only [top, pair_add_left, pair_add_right, Prod.fst_add, Prod.snd_add, q.add, q.add_right]
  grind

theorem top_symm (x y : Coefficients V) : top q x y = top q y x := by
  unfold top
  rw [add_comm, add_comm (q.B _ _)]

theorem top_add_right (x y z : Coefficients V) :
    top q x (y + z) = top q x y + top q x z := by
  rw [top_symm, top_add_left, top_symm q y, top_symm q z]

theorem top_sub_left (x y z : Coefficients V) :
    top q (x - y) z = top q x z - top q y z := by
  rw [eq_sub_iff_add_eq, ← top_add_left, sub_add_cancel]

theorem top_sub_right (x y z : Coefficients V) :
    top q x (y - z) = top q x y - top q x z := by
  rw [eq_sub_iff_add_eq, ← top_add_right, sub_add_cancel]

theorem pair_sign (b : Bool) (x y : Coefficients V) :
    pair q (sign b x) (sign b y) = pair q x y := by
  cases b <;> simp [sign, pair, q.neg_left, q.neg_right]

theorem top_sign (b : Bool) (x y : Coefficients V) :
    top q (sign b x) (sign b y) = top q x y := by
  cases b <;> simp [sign, top, pair, q.neg_left, q.neg_right, q.add_right]
  grind

set_option maxHeartbeats 800000 in
theorem top_translate (i : Bits) (x y : Coefficients V) :
    top q (translate i x) (translate i y) = top q x y := by
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [translate, top, pair, sub_eq_add_neg, q.add, q.add_right, q.neg_left, q.neg_right,
      q.symm] <;> grind

theorem signed_translation_invariance : Statements.SignedTranslationInvariance := by
  intro G V _ _ q a g x y
  rw [SignedTranslation.act, SignedTranslation.act, top_translate, top_sign]

end B0198.RamifiedCharacters
