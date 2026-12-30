module

public import B0192.Coproduct.Nullity
public import B0192.Coproduct.Incidence
public import B0192.Sylvester.Generators

@[expose] public section

namespace B0192

universe u

open Matrix

theorem satisfiesNullity_of_submatrix {R : Type*} [Ring R]
    {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]
    [DecidableEq ι] [DecidableEq μ] (A : Matrix ι κ R) (e : μ ≃ ι) (f : σ ≃ κ)
    (h : SatisfiesNullity (A.submatrix e f)) : SatisfiesNullity A := by
  intro p X hx
  obtain ⟨hl, hs⟩ := h p (X.submatrix f id) (by
    rw [Matrix.submatrix_mul_equiv, hx, Matrix.submatrix_zero]; rfl)
  rw [innerRank_submatrix_equiv, innerRank_submatrix_equiv_left, Fintype.card_congr f] at hl
  refine ⟨hl, fun C hc => ?_⟩
  have hh := hs (C.submatrix f e) (by
    rw [Matrix.submatrix_mul_equiv, hc, Matrix.submatrix_one_equiv])
  rwa [innerRank_submatrix_equiv_left, Fintype.card_congr e, Fintype.card_congr f] at hh

namespace AmalgamatedProduct

variable {E A B : Type u} [DivisionRing E] [DivisionRing A] [DivisionRing B]
  (f : E →+* A) (g : E →+* B)

theorem satisfiesNullity_stack {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq (ι ⊕ μ)] (P : Matrix ι κ A) (Q : Matrix μ κ B) :
    SatisfiesNullity (fromRows (P.map (inl f g)) (Q.map (inr f g))) := by
  let e := (Fintype.equivFin ι).symm
  let d := (Fintype.equivFin μ).symm
  let a := (Fintype.equivFin κ).symm
  apply satisfiesNullity_of_submatrix _ (Equiv.sumCongr e d) a
  have he : (fromRows (P.map (inl f g)) (Q.map (inr f g))).submatrix (Equiv.sumCongr e d) a =
      fromRows ((P.submatrix e a).map (inl f g)) ((Q.submatrix d a).map (inr f g)) := by
    ext (i | j) k <;> rfl
  rw [he]
  exact satisfiesNullity_fromRows _ _ _ _

theorem nullityBound_add {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {H : Prop} (hs : H → SplitRankCondition (AmalgamatedProduct f g))
    (P : Matrix ι κ A) (Q : Matrix ι κ B) :
    NullityBound H (P.map (inl f g) + Q.map (inr f g)) := by
  let X := P.map (inl f g)
  let Y := Q.map (inr f g)
  have he : fromBlocks X 1 (-Y) (1 : Matrix ι ι (AmalgamatedProduct f g)) =
      fromRows ((fromCols P 1).map (inl f g)) ((fromCols (-Q) 1).map (inr f g)) := by
    ext (a | b) (i | j) <;> simp [X, Y, Matrix.one_apply, apply_ite]
  have h : SatisfiesNullity (fromBlocks X 1 (-Y) (1 : Matrix ι ι (AmalgamatedProduct f g))) :=
    he.symm ▸ satisfiesNullity_stack f g (fromCols P 1) (fromCols (-Q) 1)
  apply NullityBound.of_stabilization (μ := ι) hs
  refine (h.bound H).of_equivalent (fromBlocks 1 (-1) 0 1) (fromBlocks 1 1 0 1)
    (fromBlocks 1 0 Y 1) (fromBlocks 1 0 (-Y) 1) ?_ ?_ ?_
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply, X, Y]

theorem isSylvesterDomain : IsSylvesterDomain (AmalgamatedProduct f g) := by
  let S : Set (AmalgamatedProduct f g) := {x | ∃ a b, x = inl f g a + inr f g b}
  refine isSylvesterDomain_of_generators S ⟨0, 0, by simp⟩ ⟨1, 0, by simp⟩ ?_ ?_ ?_
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by simp [add_comm]⟩
  · apply eq_top_iff.mpr
    intro x hx
    clear hx
    induction x using induction with
    | inl a => exact Subring.subset_closure ⟨a, 0, by simp⟩
    | inr b => exact Subring.subset_closure ⟨0, b, by simp⟩
    | add _ _ h h' => exact add_mem h h'
    | mul _ _ h h' => exact mul_mem h h'
  · intro H hs α β _ _ _ _ M hm
    change ∀ i j, ∃ a b, M i j = inl f g a + inr f g b at hm
    choose p q he using hm
    have hh : M = (Matrix.of p).map (inl f g) + (Matrix.of q).map (inr f g) :=
      Matrix.ext he
    rw [hh]
    exact nullityBound_add f g hs _ _

theorem exists_universal :
    ∃ U : DivRep (AmalgamatedProduct f g), U.IsUniversal ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) (AmalgamatedProduct f g)),
        rightRank (M.map U.map) = innerRank M :=
  sylvesterUniversal _ (isSylvesterDomain f g)

theorem universal_incidence_rank {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {U : DivRep (AmalgamatedProduct f g)} (hu : U.IsUniversal)
    (P : Matrix ι κ A) (Q : Matrix μ κ B) :
    IsIncidenceRank (U.map.comp ((inl f g).comp f))
      ((fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map)
      (fun _ W => Fintype.card κ - columnRank W +
        (columnRank (P * W.map f) + columnRank (Q * W.map g))) :=
  incidence_rank hu (isSylvesterDomain f g) P Q

end AmalgamatedProduct

end B0192
