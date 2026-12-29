module

public import B0177.Relation.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

namespace RankProfile

variable {R : Type u} [Ring R] {N m : ℕ} {n : Fin N → ℕ} (A : ∀ i, RM R m (n i))
  (S : Finset (Fin N)) {M : Type*} [AddCommGroup M] [Module R M]

def sumImage : PPFormula R (Fin m) := PPFormula.map (columns A S) (top _)

theorem dim_sumImage (r : SylvesterRank R) : (sumImage A S).dim r = profile r A S := by
  rw [sumImage, dim_map_top, r.rankOn_eq _ (Equiv.refl _) (Fintype.equivFin _).symm]
  rfl

theorem smulVec_columns (x : (Σ i, Fin (n i)) → M) :
    smulVec (columns A S) x = ∑ i ∈ S, smulVec (A i) (fun j => x ⟨i, j⟩) := by
  ext j
  rw [smulVec_apply, Fintype.sum_sigma, Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S) (f := fun i =>
    ∑ k, columns A S j ⟨i, k⟩ • x ⟨i, k⟩) (by
      intro i _ hi
      simp [columns, hi])]
  exact Finset.sum_congr rfl fun i hi => by simp [columns, hi, smulVec_apply]

theorem mem_sumImage (i : Fin N) (hi : i ∈ S) (x : Fin (n i) → M) :
    smulVec (A i) x ∈ (sumImage A S).sol M := by
  rw [sumImage, mem_map_sol]
  let y : ∀ j, Fin (n j) → M := Pi.single i x
  refine ⟨fun p => y p.1 p.2, mem_top_sol _, ?_⟩
  rw [smulVec_columns, Finset.sum_eq_single_of_mem i hi]
  · change smulVec (A i) (y i) = _
    rw [show y i = x by simp [y]]
  · intro j _ hj
    change smulVec (A j) (y j) = 0
    rw [show y j = 0 by simp [y, hj], smulVec_zero]

theorem sumImage_implies (φ : PPFormula R (Fin m))
    (h : ∀ (T : Type u) [AddCommGroup T] [Module R T] (i : Fin N), i ∈ S →
      ∀ x : Fin (n i) → T, smulVec (A i) x ∈ φ.sol T) :
    (sumImage A S).Implies φ := by
  intro T _ _ z hz
  rw [sumImage, mem_map_sol] at hz
  obtain ⟨x, _, rfl⟩ := hz
  rw [smulVec_columns]
  have hs : ∀ s : Finset (Fin N), s ⊆ S →
      (∑ i ∈ s, smulVec (A i) (fun j => x ⟨i, j⟩)) ∈ φ.sol T := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact zero_mem_sol _
    | @insert i s hi ih =>
      intro hsub
      rw [Finset.sum_insert hi]
      exact φ.add_mem_sol (h T i (hsub (Finset.mem_insert_self _ _)) _)
        (ih (Finset.subset_insert _ _ |>.trans hsub))
  exact hs S (Finset.Subset.refl _)

theorem sumImage_mono {T : Finset (Fin N)} (h : T ⊆ S) :
    (sumImage A T).Implies (sumImage A S) :=
  sumImage_implies A T _ fun _ _ _ i hi x => mem_sumImage A S i (h hi) x

theorem sumImage_union (T : Finset (Fin N)) :
    (sumImage A (S ∪ T)).Implies ((sumImage A S).sup (sumImage A T)) := by
  refine sumImage_implies A _ _ fun X _ _ i hi x => ?_
  rw [mem_sup_sol]
  rcases Finset.mem_union.mp hi with hi | hi
  · exact ⟨_, mem_sumImage A S i hi x, 0, zero_mem_sol _, add_zero _⟩
  · exact ⟨0, zero_mem_sol _, _, mem_sumImage A T i hi x, zero_add _⟩

end RankProfile

open RankProfile

theorem matrixRankPolymatroid : Criteria.MatrixRankPolymatroid.{u} := by
  intro R _ r N m n A
  refine ⟨?_, ?_, ?_⟩
  · rw [← dim_sumImage, sumImage, dim_map_top, show columns A ∅ = 0 by ext; simp [columns],
      r.rankOn_zero]
  · intro S T h
    rw [← dim_sumImage, ← dim_sumImage]
    exact dim_le_of_implies r (sumImage_mono A _ h)
  · intro S T
    simp only [← dim_sumImage]
    rw [← dim_sup_add_dim_inf r (sumImage A S) (sumImage A T)]
    exact add_le_add (dim_le_of_implies r (sumImage_union A S T))
      (dim_le_of_implies r (implies_inf (sumImage_mono A _ Finset.inter_subset_left)
        (sumImage_mono A _ Finset.inter_subset_right)))

end B0177
