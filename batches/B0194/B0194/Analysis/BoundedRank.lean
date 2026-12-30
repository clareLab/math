module

public import B0194.Analysis.OperatorMatrix

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

variable {G : Type*} [Group G] {m n l s t : ℕ}

theorem operator_upperTriangular (A : Mat (Bounded G) m n) (C : Mat (Bounded G) m t)
    (B : Mat (Bounded G) s t) (x : L2 (Fin (n + t) × G)) :
    operator (upperTriangular A C B) x =
      extendLeft m s (operator A (restrictLeft n t x)) +
        extendLeft m s (operator C (restrictRight n t x)) +
          extendRight m s (operator B (restrictRight n t x)) := by
  apply component_ext
  intro i
  rw [component_operator, Fin.sum_univ_add, map_add, map_add]
  induction i using Fin.addCases with
  | left i =>
    have hl (y : L2 (Fin m × G)) :
        component (Fin.castAdd s i) (extendLeft m s y) = component i y :=
      lp.ext (funext fun p => coordinateExtend_apply_self _ _ _ i p.2)
    have hr (y : L2 (Fin s × G)) : component (Fin.castAdd s i) (extendRight m s y) = 0 :=
      lp.ext (funext fun p => coordinateExtend_apply_of_not_mem _ _ _ _
        (fun j h => castAdd_ne_natAdd i j h.symm) p.2)
    rw [hl, hl, hr, add_zero, component_operator, component_operator]
    simp only [upperTriangular_apply_castAdd_castAdd, upperTriangular_apply_castAdd_natAdd]
    rfl
  | right i =>
    have hl (y : L2 (Fin m × G)) : component (Fin.natAdd m i) (extendLeft m s y) = 0 :=
      lp.ext (funext fun p => coordinateExtend_apply_of_not_mem _ _ _ _
        (fun j => castAdd_ne_natAdd j i) p.2)
    have hr (y : L2 (Fin s × G)) :
        component (Fin.natAdd m i) (extendRight m s y) = component i y :=
      lp.ext (funext fun p => coordinateExtend_apply_self _ _ _ i p.2)
    rw [hl, hl, hr, zero_add, zero_add, component_operator]
    simp only [upperTriangular_apply_natAdd_castAdd, upperTriangular_apply_natAdd_natAdd]
    have hz (v : L2 (Fin 1 × G)) : (0 : Bounded G).val v = 0 := rfl
    simp only [hz, Finset.sum_const_zero, zero_add]
    rfl

def boundedRank (A : Mat (Bounded G) m n) : ℝ := vnDim (operator A).range

theorem boundedRank_add_kernel (A : Mat (Bounded G) m n) :
    boundedRank A + vnDim (operator A).ker = n := by
  rw [boundedRank, vnDim_range_add_vnDim_ker _ (operator_commutes A), Fintype.card_fin]

theorem boundedRank_mul_le (A : Mat (Bounded G) l m) (B : Mat (Bounded G) m n) :
    boundedRank (A * B) ≤ boundedRank A ∧ boundedRank (A * B) ≤ boundedRank B := by
  constructor
  · rw [boundedRank, operator_mul]
    exact vnDim_mono (by rintro _ ⟨x, rfl⟩; exact ⟨operator B x, rfl⟩)
  have hk : (operator B).ker ≤ (operator (A * B)).ker := by
    intro x hx
    rw [operator_mul]
    change operator A (operator B x) = 0
    rw [show operator B x = 0 from hx, map_zero]
  linarith [boundedRank_add_kernel (A * B), boundedRank_add_kernel B, vnDim_mono hk]

theorem boundedRank_triangular (A : Mat (Bounded G) m n) (C : Mat (Bounded G) m t)
    (B : Mat (Bounded G) s t) :
    boundedRank A + boundedRank B ≤ boundedRank (upperTriangular A C B) := by
  let U := operator (upperTriangular A C B)
  let V := U.range.topologicalClosure
  let P := restrictRight (G := G) m s
  have hp : CommutesWithRightTranslations P := coordinateRestrict_commutes _ _
  have hv : IsRightInvariant V := IsRightInvariant.closure
    (range_invariant (operator_commutes _))
  have hd := vnDim_map_add_vnDim_ker_inf P hp V (Submodule.isClosed_topologicalClosure _) hv
  have hb : (operator B).range ≤ V.map P.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    refine ⟨U (extendRight n t x), U.range.le_topologicalClosure ⟨_, rfl⟩, ?_⟩
    change restrictRight m s (operator (upperTriangular A C B) (extendRight n t x)) = operator B x
    rw [operator_upperTriangular, map_add, map_add, restrictRight_extendLeft,
      restrictRight_extendLeft, restrictRight_extendRight, restrictRight_extendRight,
      zero_add, zero_add]
  have ha : (operator A).range.map (extendLeft (G := G) m s).toLinearMap ≤ P.ker ⊓ V := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨restrictRight_extendLeft _ _ _, U.range.le_topologicalClosure
      ⟨extendLeft n t x, ?_⟩⟩
    change operator (upperTriangular A C B) (extendLeft n t x) = extendLeft m s (operator A x)
    rw [operator_upperTriangular, restrictLeft_extendLeft, restrictRight_extendLeft,
      map_zero, map_zero, map_zero, map_zero, add_zero, add_zero]
  have hl := vnDim_mono ha
  unfold extendLeft at hl
  rw [vnDim_map_coordinateExtend] at hl
  have ht : vnDim V = boundedRank (upperTriangular A C B) := vnDim_closure _
  exact (add_le_add hl (vnDim_mono hb)).trans_eq ((add_comm _ _).trans (hd.trans ht))

theorem boundedRank_directSum (A : Mat (Bounded G) m n) (B : Mat (Bounded G) s t) :
    boundedRank (directSum A B) = boundedRank A + boundedRank B := by
  refine le_antisymm ?_ (boundedRank_triangular A 0 B)
  have hr : (operator (directSum A B)).range ≤
      (operator A).range.map (extendLeft (G := G) m s).toLinearMap ⊔
      (operator B).range.map (extendRight (G := G) m s).toLinearMap := by
    rintro _ ⟨x, rfl⟩
    change operator (upperTriangular A 0 B) x ∈ _
    rw [operator_upperTriangular, operator_zero, zero_apply, map_zero,
      add_zero]
    exact Submodule.add_mem_sup ⟨_, ⟨restrictLeft n t x, rfl⟩, rfl⟩
      ⟨_, ⟨restrictRight n t x, rfl⟩, rfl⟩
  have hh := vnDim_mono hr
  rw [vnDim_sup (orthogonal_extendLeft_extendRight (operator A).range
    (operator B).range)] at hh
  unfold extendLeft extendRight at hh
  rw [vnDim_map_coordinateExtend, vnDim_map_coordinateExtend] at hh
  exact hh

def boundedSylvester (G : Type*) [Group G] : SylvesterRank (Bounded G) where
  rank := boundedRank
  rank_nonneg _ := vnDim_nonneg _
  rank_zero m n := by
    rw [boundedRank, operator_zero]
    change vnDim (LinearMap.range (0 : L2 (Fin n × G) →ₗ[ℂ] L2 (Fin m × G))) = 0
    rw [LinearMap.range_zero, vnDim_bot]
  rank_one := by
    have h : (operator (1 : Mat (Bounded G) 1 1)).range = ⊤ := by
      exact eq_top_iff.mpr fun x _ => ⟨x, operator_one x⟩
    rw [boundedRank, h, vnDim_top, Fintype.card_fin, Nat.cast_one]
  rank_mul_le_left A B := (boundedRank_mul_le A B).1
  rank_mul_le_right A B := (boundedRank_mul_le A B).2
  rank_directSum := boundedRank_directSum
  le_rank_upperTriangular := boundedRank_triangular

theorem boundedRank_faithful (A : Mat (Bounded G) m n) (ha : boundedRank A = 0) : A = 0 := by
  have hh := eq_bot_of_vnDim_eq_zero (operator A).range.topologicalClosure
    (Submodule.isClosed_topologicalClosure _)
    (IsRightInvariant.closure (range_invariant (operator_commutes A)))
    ((vnDim_closure _).trans ha)
  apply operator_injective
  rw [operator_zero]
  apply ContinuousLinearMap.ext
  intro x
  have hx : operator A x ∈ (operator A).range.topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  rwa [hh, Submodule.mem_bot] at hx

end B0194.GroupVonNeumannAlgebra
