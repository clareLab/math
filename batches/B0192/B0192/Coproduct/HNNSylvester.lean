module

public import B0192.Coproduct.HNNNullity

@[expose] public section

namespace B0192

universe u

open Matrix

theorem NullityBound.of_inverse {R : Type*} [Ring R]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {H : Prop} (hs : H → SplitRankCondition R)
    (A B : Matrix ι κ R) (T S : Matrix κ κ R) (ht : T * S = 1) (hs' : S * T = 1)
    (hm : SatisfiesNullity (fromBlocks A B (-1) T)) :
    NullityBound H (A + B * S) := by
  apply NullityBound.of_stabilization (μ := κ) hs
  refine (hm.bound H).of_equivalent (fromBlocks 1 (-(B * S)) 0 S) (fromBlocks 1 B 0 T)
    (fromBlocks 1 0 S 1) (fromBlocks 1 0 (-S) 1) ?_ ?_ ?_
  · simp [fromBlocks_multiply, ht, fromBlocks_one]
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply, Matrix.mul_assoc, hs']

namespace RingHNNExtension

variable {E D : Type u} [DivisionRing E] [DivisionRing D] (f g : E →+* D)

theorem nullityBound_of_generators {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {H : Prop}
    (hs : H → SplitRankCondition (RingHNNExtension f g)) (P Q C : Matrix ι κ D) :
    NullityBound H (incidenceMatrix f g P Q + (C.map (of f g)) *
      diagonal (fun _ : κ => tInv f g)) := by
  let T := diagonal (fun _ : κ => t f g)
  let S := diagonal (fun _ : κ => tInv f g)
  have ht : T * S = 1 := by
    unfold T S
    rw [diagonal_mul_diagonal]
    simp [t_mul_tInv]
  have hs' : S * T = 1 := by
    unfold T S
    rw [diagonal_mul_diagonal]
    simp [tInv_mul_t]
  apply NullityBound.of_inverse hs _ _ T S ht hs'
  have he : fromBlocks (incidenceMatrix f g P Q) (C.map (of f g)) (-1) T =
      incidenceMatrix f g (fromBlocks P C (-1) (0 : Matrix κ κ D)) (fromBlocks Q 0 0 1) := by
    ext (a | b) (i | j) <;>
      simp [T, incidenceMatrix, Matrix.one_apply, diagonal_apply, apply_ite, ite_mul] <;>
      split <;> intro <;> contradiction
  rw [he]
  exact satisfiesNullity_incidenceMatrix _ _ _ _

theorem isSylvesterDomain : IsSylvesterDomain (RingHNNExtension f g) := by
  let := (of_injective f g).nontrivial
  let S : Set (RingHNNExtension f g) :=
    {x | ∃ a b c, x = of f g a + of f g b * t f g + of f g c * tInv f g}
  refine isSylvesterDomain_of_generators S ⟨0, 0, 0, by simp⟩ ⟨1, 0, 0, by simp⟩ ?_ ?_ ?_
  · rintro _ ⟨a, b, c, rfl⟩
    refine ⟨-a, -b, -c, ?_⟩
    rw [map_neg, map_neg, map_neg, neg_mul, neg_mul]
    abel
  · apply eq_top_iff.mpr
    intro x hx
    clear hx
    induction x using induction with
    | of a => exact Subring.subset_closure ⟨a, 0, 0, by simp⟩
    | t => exact Subring.subset_closure ⟨0, 1, 0, by simp⟩
    | tInv => exact Subring.subset_closure ⟨0, 0, 1, by simp⟩
    | add _ _ h h' => exact add_mem h h'
    | mul _ _ h h' => exact mul_mem h h'
  · intro H hs α β _ _ _ _ M hm
    change ∀ i j, ∃ a b c, M i j = of f g a + of f g b * t f g + of f g c * tInv f g at hm
    choose p q c he using hm
    have hh : M = incidenceMatrix f g (Matrix.of p) (Matrix.of q) +
        (Matrix.of c).map (of f g) * diagonal (fun _ : β => tInv f g) := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_diagonal]
      exact he i j
    rw [hh]
    exact nullityBound_of_generators f g hs _ _ _

theorem exists_universal :
    ∃ U : DivRep (RingHNNExtension f g), U.IsUniversal ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) (RingHNNExtension f g)),
        rightRank (M.map U.map) = innerRank M :=
  sylvesterUniversal _ (isSylvesterDomain f g)

theorem universal_incidence_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : DivRep (RingHNNExtension f g)} (hu : U.IsUniversal) (P Q : Matrix ι κ D) :
    IsIncidenceRank (U.map.comp ((of f g).comp f)) ((incidenceMatrix f g P Q).map U.map)
      (fun _ W => Fintype.card κ - columnRank W +
        columnRank (fromCols (P * W.map f) (Q * W.map g))) :=
  incidence_rank hu (isSylvesterDomain f g) P Q

end RingHNNExtension

end B0192
