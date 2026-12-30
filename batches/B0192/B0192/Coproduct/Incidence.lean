module

public import B0192.Coproduct.Derivation
public import B0192.Sylvester.IncidenceRank

@[expose] public section

namespace B0192.AmalgamatedProduct

universe u

open Matrix

variable {E A B D : Type u} [DivisionRing E] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  {f : E →+* A} {g : E →+* B} {U : DivRep (AmalgamatedProduct f g)}
  {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

theorem columnRank_fromBlocks (P : Matrix ι κ D) (Q : Matrix μ κ D) :
    columnRank (fromCols (fromRows P Q) (fromRows (0 : Matrix ι κ D) Q)) =
      columnRank P + columnRank Q := by
  classical
  rw [columnRank_eq_innerRank, columnRank_eq_innerRank, columnRank_eq_innerRank,
    fromCols_fromRows_eq_fromBlocks]
  refine le_antisymm ?_ ((isSylvesterDomain_divisionRing D).add_le_innerRank_fromBlocks' P Q Q)
  rw [← fromRows_fromCols_eq_fromBlocks]
  refine (innerRank_fromRows_le _ _).trans (add_le_add (innerRank_fromCols_zero _).le ?_)
  have he : fromCols Q Q = Q * fromCols 1 1 := by rw [mul_fromCols, Matrix.mul_one]
  rw [he]
  exact innerRank_mul_le_left _ _

theorem incidenceCost_fromRows (P : Matrix ι κ A) (Q : Matrix μ κ B) (W : Matrix κ σ E) :
    incidenceCost (U.map.comp ((inl f g).comp f))
      ((fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map)
      ((fromRows (0 : Matrix ι κ (AmalgamatedProduct f g)) (Q.map (inr f g))).map U.map) W =
    Fintype.card κ - columnRank W +
      (columnRank (P * W.map f) + columnRank (Q * W.map g)) := by
  let l := U.map.comp (inl f g)
  let r := U.map.comp (inr f g)
  have he : l.comp f = r.comp g := by
    ext x
    exact congrArg U.map (inl_apply_eq f g x)
  have hm : (fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map =
      fromRows (P.map l) (Q.map r) := by ext (a | b) j <;> rfl
  have hn : (fromRows (0 : Matrix ι κ (AmalgamatedProduct f g)) (Q.map (inr f g))).map U.map =
      fromRows (0 : Matrix ι κ U.D) (Q.map r) := by
    ext (a | b) j
    · exact map_zero U.map
    · rfl
  have hl : P.map l * W.map (l.comp f) = (P * W.map f).map l := Matrix.map_mul.symm
  have hr : Q.map r * W.map (l.comp f) = (Q * W.map g).map r := by
    rw [he, Matrix.map_mul]
    rfl
  unfold incidenceCost
  rw [hm, hn, fromRows_mul, fromRows_mul, Matrix.zero_mul]
  change _ + columnRank (fromCols (fromRows (P.map l * W.map (l.comp f))
    (Q.map r * W.map (l.comp f))) (fromRows 0 (Q.map r * W.map (l.comp f)))) = _
  rw [hl, hr, columnRank_fromBlocks, columnRank_map, columnRank_map]

theorem incidence_rank (hu : U.IsUniversal) (hr : IsSylvesterDomain (AmalgamatedProduct f g))
    (P : Matrix ι κ A) (Q : Matrix μ κ B) :
    IsIncidenceRank (U.map.comp ((inl f g).comp f))
      ((fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map)
      (fun _ W => Fintype.card κ - columnRank W +
        (columnRank (P * W.map f) + columnRank (Q * W.map g))) := by
  classical
  refine incidence_rank_of_derivation hu hr _ _
    (fromRows (0 : Matrix ι κ (AmalgamatedProduct f g)) (Q.map (inr f g)))
    _ (fun n W => (incidenceCost_fromRows P Q W).symm) ?_
  intro l w hw
  obtain ⟨δ, hd, hl, hh⟩ := exists_derivation (l.comp U.map) w (f := f) (g := g) hw
  let d : ι ⊕ μ → Module.End ℤ U.D := Sum.elim (fun _ => 0) (fun _ => -w)
  refine ⟨δ, diagonal d, hd, fun a => hl (f a), ?_⟩
  ext i j : 1
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i with
  | inl a => simp [d, hl]
  | inr b => simp [d, hh, sub_eq_add_neg]

end B0192.AmalgamatedProduct
