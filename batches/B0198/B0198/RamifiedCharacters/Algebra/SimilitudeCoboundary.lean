module

public import B0198.RamifiedCharacters.Algebra.CochainSimilitude
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem similitude_coboundary : Statements.SimilitudeCoboundary := by
  intro V G _ _ q L hL i T u hi hT hu hQ X α D P H hd hr ha g h k
  have mul (a b : G) (v : Coefficients V) : D (a * b) v = D a (D b v) :=
    Prod.ext (hT a b _) (Prod.ext (hT a b _) (Prod.ext (hT a b _) (hT a b _)))
  have shift (a b : G) (v : Coefficients V) :
      D a (translate (i b) v) = translate (i b) (D a v) :=
    diagonal_translate (T a) (i b) v
  have first : X g + translate (i g) (D g (X h)) - P g h = X (g * h) :=
    sub_sub_cancel _ _
  have second : D g (X h) + translate (i h) (D (g * h) (X k)) - D g (P h k) =
      D g (X (h * k)) := by
    rw [mul, ← shift, ← map_add, ← map_sub]
    exact congrArg (D g) (sub_sub_cancel _ _)
  have third : P g h + P (g * h) k - translate (i g) (D g (P h k)) = P g (h * k) := by
    simp only [P, map_sub, map_add, shift, translate_sub, translate_add, hi, mul,
      translate_compose, mul_assoc]
    abel
  have e := coboundary q L hL (i g) (i h) (i k) (X g) (D g (X h))
    (D (g * h) (X k)) (P g h) (D g (P h k)) (P (g * h) k) (α g) (α h)
    (hd g h) (hr g h k) (hd _ _)
  have scale : cochain q (i h) (i k) (D g (X h)) (D (g * h) (X k)) (D g (P h k)) (α h) =
      u g * H h k := by
    rw [mul]
    exact cochain_similitude q (T g) (u g) (hu g) (hQ g) _ _ _ _ _ _
  rw [scale, first, second, third, ← hi, ← hi, ← cochain_centre q _ _ _ _ _ (ha g h)] at e
  exact e

end B0198.RamifiedCharacters
