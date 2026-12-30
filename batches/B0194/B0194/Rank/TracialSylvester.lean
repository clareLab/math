module

public import B0194.Rank.TracialBlocks

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

theorem operator_zero (x : X.Space n) :
    X.operator (0 : Mat (MonoidAlgebra ℂ F) m n) x = 0 := by
  refine PiLp.ext fun i => ?_
  simp [operator_apply]

theorem rank_zero (X : TracialRepresentation F) (m n : ℕ) :
    X.rank (0 : Mat (MonoidAlgebra ℂ F) m n) = 0 := by
  have he : (X.operator (0 : Mat (MonoidAlgebra ℂ F) m n)).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (operator_zero _)
  simp [rank, he]

theorem rank_one (X : TracialRepresentation F) :
    X.rank (1 : Mat (MonoidAlgebra ℂ F) 1 1) = 1 := by
  have he : (X.operator (1 : Mat (MonoidAlgebra ℂ F) 1 1)).range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨x, PiLp.ext fun i => ?_⟩
    change X.operator (1 : Mat (MonoidAlgebra ℂ F) 1 1) x i = _
    simp [operator_apply, Matrix.one_apply, Subsingleton.elim i (0 : Fin 1)]
  have ht (x : X.Space 1) : (⊤ : Submodule ℂ (X.Space 1)).topologicalClosure.starProjection x =
      x := Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _
        (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ (X.Space 1))))
  simp [rank, he, ht, PiLp.norm_single, X.unit]

theorem dim_triangular (A : Mat (MonoidAlgebra ℂ F) m n)
    (C : Mat (MonoidAlgebra ℂ F) m t) (B : Mat (MonoidAlgebra ℂ F) s t) :
    X.rank A + X.rank B ≤ X.rank (upperTriangular A C B) := by
  let U := X.operator (upperTriangular A C B)
  let V := U.range.topologicalClosure
  let T := (X.select (Fin.natAdd m) : X.Space (m + s) →L[ℂ] X.Space s).comp V.starProjection
  have ht : Equivariant T :=
    (select_equivariant _).comp (operator_equivariant _).projection
  have hb : (X.operator B).range ≤ T.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨U (join 0 x), ?_⟩
    have hv : U (join 0 x) ∈ V := U.range.le_topologicalClosure ⟨_, rfl⟩
    change X.select (Fin.natAdd m) (V.starProjection (U (join 0 x))) = X.operator B x
    rw [Submodule.starProjection_eq_self_iff.mpr hv]
    unfold U
    rw [operator_join]
    exact PiLp.ext fun i => join_right _ _ i
  have ha : (leftBlock s (X.operator A)).range ≤ V := by
    rintro _ ⟨x, rfl⟩
    refine U.range.le_topologicalClosure ⟨join x 0, ?_⟩
    change X.operator (upperTriangular A C B) _ = leftBlock s (X.operator A) x
    rw [operator_join, map_zero, map_zero, add_zero, leftBlock, comp_apply, join_zero_right]
  have hk : Vᗮ ⊔ (leftBlock s (X.operator A)).range ≤ T.ker := by
    refine sup_le ?_ ?_
    · intro x hx
      change X.select (Fin.natAdd m) (V.starProjection x) = 0
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr hx, map_zero]
    · intro x hx
      change X.select (Fin.natAdd m) (V.starProjection x) = 0
      rw [Submodule.starProjection_eq_self_iff.mpr (ha hx)]
      obtain ⟨y, rfl⟩ := hx
      change X.select (Fin.natAdd m) (leftBlock s (X.operator A) y) = 0
      rw [leftBlock, comp_apply, join_zero_right]
      exact PiLp.ext fun i => join_right _ _ i
  have hl := dim_mono hk
  rw [dim_sup (Submodule.orthogonal_le ha), dim_leftBlock _ (operator_equivariant A)] at hl
  change dim (X.operator A).range + dim (X.operator B).range ≤ dim U.range
  have hv : dim V = dim U.range := dim_closure _
  linarith [dim_mono hb, dim_orthogonal V, ht.rank_nullity]

theorem rank_directSum (A : Mat (MonoidAlgebra ℂ F) m n)
    (B : Mat (MonoidAlgebra ℂ F) s t) :
    X.rank (directSum A B) = X.rank A + X.rank B := by
  refine le_antisymm ?_ (dim_triangular A 0 B)
  have he : (X.operator (directSum A B)).range ≤
      (leftBlock s (X.operator A)).range ⊔ (rightBlock m (X.operator B)).range := by
    rintro _ ⟨x, rfl⟩
    change X.operator (upperTriangular A 0 B) x ∈ _
    rw [← join_select x, operator_join, operator_zero, add_zero, ← join_add]
    refine Submodule.add_mem_sup ⟨X.select (Fin.castAdd t) x, ?_⟩
      ⟨X.select (Fin.natAdd n) x, ?_⟩
    · exact join_zero_right _
    · exact join_zero_left _
  have ho : (leftBlock s (X.operator A)).range ≤ (rightBlock m (X.operator B)).rangeᗮ := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    change ⟪rightBlock m (X.operator B) y, leftBlock s (X.operator A) x⟫_ℂ = 0
    rw [leftBlock, rightBlock, comp_apply, comp_apply, join_zero_right, join_zero_left,
      PiLp.inner_apply, Fin.sum_univ_add]
    simp [join_right, join_left]
  have hl := dim_mono he
  rw [dim_sup ho, dim_leftBlock _ (operator_equivariant A),
    dim_rightBlock _ (operator_equivariant B)] at hl
  exact hl

def sylvesterRank (X : TracialRepresentation F) : SylvesterRank (MonoidAlgebra ℂ F) where
  rank A := X.rank A
  rank_nonneg _ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rank_zero := X.rank_zero
  rank_one := X.rank_one
  rank_mul_le_left A B := by
    apply dim_mono
    rw [operator_mul]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  rank_mul_le_right A B := by
    have hk : (X.operator B).ker ≤ (X.operator (A * B)).ker := by
      intro x hx
      change X.operator (A * B) x = 0
      rw [operator_mul, comp_apply, show X.operator B x = 0 from hx, map_zero]
    change dim (X.operator (A * B)).range ≤ dim (X.operator B).range
    linarith [dim_mono hk, (operator_equivariant (X := X) B).rank_nullity,
      (operator_equivariant (X := X) (A * B)).rank_nullity]
  rank_directSum := rank_directSum
  le_rank_upperTriangular := dim_triangular

end B0194.TracialRepresentation
