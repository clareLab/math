module

public import SelbergDefinitions.Reflection.Setup
public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section
open Complex DirichletCharacter
open scoped ComplexConjugate

namespace Selberg.Reflection

def pbar (i : PrimChar) : PrimChar := ⟨i.q, i.pos, i.χ⁻¹, by
  rw [isPrimitive_def, conductor_inv]
  exact i.prim⟩

def charsP : Chars PrimChar where
  bar := pbar
  bar_bar i := by
    obtain ⟨q, hq, χ, hχ⟩ := i
    simp only [pbar]
    congr 1
    exact inv_inv χ
  val i n := i.χ n
  val_norm i n := i.χ.norm_le_one _
  val_bar i n := by
    have : NeZero i.q := ⟨i.pos.ne'⟩
    change i.χ⁻¹ n = conj (i.χ n)
    rw [← MulChar.star_apply', RCLike.star_def]
  q i := i.q
  q_ge i := by exact_mod_cast i.pos

end Selberg.Reflection
