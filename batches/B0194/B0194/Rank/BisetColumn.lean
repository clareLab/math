module

public import B0194.Rank.BisetStabilizer

@[expose] public noncomputable section

namespace B0194.Biset

open Filter Topology MonoidAlgebra
open scoped Classical InnerProductSpace InnerProduct

universe u

variable {F G : Type*} [Group F] [Group G] {q : F →* G} {X : Biset.{u} F}
  {S : Finset F} {a : Fin X.n} {m n : ℕ}

def column (X : Biset.{u} F) (a : Fin X.n) (y : Fin m → MonoidAlgebra ℂ F) :
    L2 ((Fin m × Fin X.n) × X.H) :=
  ∑ j, (y j).coeff.sum fun g c =>
    lp.single 2 ((j, (X.point g a).1), (X.point g a).2) c

theorem column_apply (y : Fin m → MonoidAlgebra ℂ F) (j : Fin m) (b : Fin X.n) (k : X.H) :
    (X.column a y : (Fin m × Fin X.n) × X.H → ℂ) ((j, b), k) =
      (X.block (y j) b a).coeff k := by
  rw [column, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [coeff_block, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [lp.single_apply, Pi.single_apply, true_and, Prod.ext_iff, eq_comm]
  · intro l _ hl
    rw [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun g _ => lp.single_apply_ne _ _ _ fun e =>
      hl (congrArg (fun z => z.1.1) e.symm)

def basisVector {ι H : Type*} [Group H] (i : ι) : L2 (ι × H) :=
  lp.single 2 (i, 1) 1

theorem column_matrix (A : Mat (MonoidAlgebra ℂ F) m n) (j : Fin n) :
    X.column a (A.col j) = convolveCLM (X.matrix A) (basisVector (j, a)) := by
  refine lp.ext (funext fun ⟨⟨k, b⟩, g⟩ => ?_)
  rw [column_apply, basisVector, convolveCLM_single_one]
  rfl

theorem Good.norm (h : X.Good q (tests S) a) (y : Fin m → MonoidAlgebra ℂ F)
    (hy : ∀ j, (y j).coeff.support ⊆ S) :
    ‖X.column a y‖ ^ 2 = ‖markedColumn q y‖ ^ 2 := by
  have he : ⟪X.column a y, X.column a y⟫_ℂ = ⟪markedColumn q y, markedColumn q y⟫_ℂ := by
    nth_rw 1 [column, markedColumn]
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum, Finsupp.sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [lp.inner_single_left, column_apply]
    let : DecidableEq (Fin m) := Classical.typeDecidableEq _
    rw [lp.inner_single_left, markedColumn_apply,
      h.coeff _ (hy j) (hy j hg)]
  have he' := congrArg (RCLike.re (K := ℂ)) he
  rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at he'

theorem Good.projection (h : X.Good q (tests S) a) (h1 : 1 ∈ S)
    (y : Fin m → MonoidAlgebra ℂ F) (hy : ∀ j, (y j).coeff.support ⊆ S) (j : Fin m) :
    projectionForm (basisVector (j, a)) (X.column a y) =
      projectionForm (basisVector j) (markedColumn q y) := by
  have he := h.coeff (y j) (hy j) h1
  rw [show X.point 1 a = (a, 1) by simp [point], map_one q] at he
  unfold basisVector
  rw [projectionForm, projectionForm, inner_single_one_left, inner_single_one_left,
    column_apply, markedColumn_apply, h.norm y hy, he]

def columnForm (q : F →* G) (A : Mat (MonoidAlgebra ℂ F) m m) : ℝ :=
  ∑ j, projectionForm (basisVector j) (markedColumn q (A.col j))

def support (A : Mat (MonoidAlgebra ℂ F) m m) : Finset F :=
  insert 1 (Finset.univ.biUnion fun t : Fin m × Fin m => (A t.1 t.2).coeff.support)

theorem Good.columnForm_le (A : Mat (MonoidAlgebra ℂ F) m m)
    (h : X.Good q (tests (support A)) a) :
    columnForm q A ≤ ∑ j, ‖(convolveCLM (X.matrix A)).range.topologicalClosure.starProjection
      (basisVector (j, a))‖ ^ 2 := by
  refine Finset.sum_le_sum fun j _ => ?_
  have hy (k) : (A.col j k).coeff.support ⊆ support A :=
    fun _ hg => Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨(k, j), Finset.mem_univ _, hg⟩)
  rw [← h.projection (Finset.mem_insert_self _ _) _ hy j, column_matrix]
  exact projectionForm_le _ _ _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)

theorem columnForm_bound (A : Mat (MonoidAlgebra ℂ F) m m)
    (P : Finset (Fin X.n)) (h : ∀ a ∈ P, X.Good q (tests (support A)) a) :
    P.card * columnForm q A ≤ vnRank (X.matrix A) := by
  rw [vnRank_eq_vnDim, opRange_eq_range]
  unfold vnDim
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) ?_)
  · exact Finset.sum_le_sum fun a ha => (h a ha).columnForm_le A
  · exact fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end B0194.Biset
