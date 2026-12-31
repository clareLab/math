module

public import B0198.RamifiedCharacters.Algebra.SignedTranslation
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {V G : Type} [AddCommGroup V] [Group G]

theorem double_coordinates_sub (x y : Coefficients V) :
    doubleCoordinates (x - y) = doubleCoordinates x - doubleCoordinates y := by
  ext <;> simp only [doubleCoordinates, Prod.fst_sub, Prod.snd_sub] <;> abel

theorem double_coordinates_diff (a : SignedTranslation G) (X : G → Coefficients V)
    (g h : G) (hd : doubleCoordinates (a.diff X g h) = 0) :
    doubleCoordinates (X (g * h)) =
      doubleCoordinates (X g) + doubleCoordinates (a.act g (X h)) := by
  rw [SignedTranslation.diff, double_coordinates_sub, sub_eq_zero] at hd
  rw [← hd]
  ext <;> simp only [doubleCoordinates, Prod.fst_add, Prod.snd_add] <;> abel

theorem double_coordinates_action (h4 : ∀ w : V, w + w + (w + w) = 0)
    (a : SignedTranslation G) (g : G) (x : Coefficients V) :
    doubleCoordinates (a.act g x) =
      let d := doubleCoordinates x
      (d.1, if (a.i g).u then d.1 + d.2.1 else d.2.1,
        if (a.i g).a then d.1 + d.2.2 else d.2.2) := by
  have neg (w : V) : -(w + w) = w + w := neg_eq_of_add_eq_zero_right (h4 w)
  have dn (w : V) : -w + -w = w + w := by rw [← neg_add, neg]
  have sub (v w : V) : v - w + (v - w) = v + v + (w + w) := by
    rw [sub_eq_add_neg, add_add_add_comm, dn]
  have da (v w : V) : -v + w + (-v + w) = v + v + (w + w) := by
    rw [add_add_add_comm, dn]
  unfold SignedTranslation.act
  generalize a.i g = i
  cases a.s g <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [sign, translate, doubleCoordinates, sub, dn, da]

end B0198.RamifiedCharacters
