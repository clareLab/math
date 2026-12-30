module

public import B0192.Coproduct.Kernel
public import B0192.Sylvester.RowPartition

@[expose] public section

namespace B0192.AmalgamatedProduct

universe u

open Matrix

variable {E A B : Type u} [Ring E] [DivisionRing A] [DivisionRing B]
  {f : E →+* A} {g : E →+* B} {U : DivRep (AmalgamatedProduct f g)}
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem columnRank_fromRows (hu : U.IsUniversal) (hr : IsSylvesterDomain (AmalgamatedProduct f g))
    (F : Subfield U.D) (hf : ∀ a, U.map (inl f g (f a)) ∈ F)
    (P : Matrix ι κ A) (Q : Matrix μ κ B) (X : Matrix κ Unit U.D)
    (hx : (fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map * X = 0)
    (hi : LinearIndependent F (fun j => X j ())) :
    columnRank ((fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map) =
      columnRank P + columnRank Q := by
  let l := U.map.comp (inl f g)
  let r := U.map.comp (inr f g)
  have he : (fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map =
      fromRows (P.map l) (Q.map r) := by
    ext (a | b) j <;> rfl
  rw [he, ← columnRank_map l P, ← columnRank_map r Q]
  refine columnRank_fromRows_of_annihilator _ _ fun Y hy => ?_
  rw [← he] at hy
  exact mul_fromRows_eq_zero hu hr F hf P Q X hx hi Y hy

end B0192.AmalgamatedProduct
