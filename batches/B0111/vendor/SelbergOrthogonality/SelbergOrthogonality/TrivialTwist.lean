module

public import SelbergDefinitions.Statement.Basic

public section

namespace Selberg

theorem twist_trivial (a : Coeff) : twist a PrimChar.one = a := by
  ext n
  change a n * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = a n
  rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]

end Selberg
