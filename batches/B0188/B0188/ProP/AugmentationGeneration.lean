module

public import B0188.ProP.GeneratorsModulo

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module Filter

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c)
  {ι : Type w}

local notation "A" => completedGroupAlgebra G k

variable (P : Set (Fin a → completedGroupAlgebra G k))
  (U : OpenNormalSubgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem projected_column_mem (j : Fin c) :
    projectedColumn U k a (fun i => M i j) ∈ columnImage M U := by
  refine ⟨Pi.single j 1, funext fun i => ?_⟩
  rw [matrixColumns_apply]
  simp [Pi.single_apply, projectedColumn, apply_ite]

variable [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] (hG : IsProPGroup p G)

include hG in
theorem projected_mem_of_generators
    (h : ∀ y ∈ P, ∃ d : Fin c → k,
      y - ∑ j, d j • (fun i => M i j) ∈ closedAugmentationSpan P)
    (y : Fin a → A) (hy : y ∈ P) : projectedColumn U k a y ∈ columnImage M U := by
  classical
  let C := GroupQuotient U
  let F := projectedColumn U k a
  let W := columnImage M U
  let z := fun g : C => MonoidAlgebra.single g (1 : k) - 1
  have hh (n : ℕ) (l : List C) (hl : Nat.card C ≤ n + l.length) :
      ∀ x ∈ P, (fun i => F x i * (l.map z).prod) ∈ W := by
    induction n generalizing l with
    | zero =>
      have he : (l.map z).prod = 0 :=
        prod_single_sub_one_eq_zero p _ _ rfl (hG.isPGroup_quotient U) l (by simpa using hl)
      intro x _
      rw [he, show (fun i => F x i * 0) = 0 by funext i; exact mul_zero _]
      exact W.zero_mem
    | succ n ih =>
      intro x hx
      let L := columnMulRight a (l.map z).prod
      have ha (v : Fin a → A) (hv : v ∈ augmentationSpan P) : L (F v) ∈ W := by
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨u, hu, g, rfl⟩ := hv
          let b := QuotientGroup.mk' U.toSubgroup g
          have hb := ih (b :: l) (by simp only [List.length_cons]; omega) u hu
          have he : L (F (fun i => u i * (groupElement k g - 1))) =
              fun i => F u i * ((b :: l).map z).prod := by
            funext i
            change quotientEvaluation k U (u i * (groupElement k g - 1)) * (l.map z).prod = _
            rw [map_mul, map_sub, map_one, quotientEvaluation_groupElement, mul_assoc,
              List.map_cons, List.prod_cons]
            rfl
          rw [he]
          exact hb
        | zero => rw [map_zero, map_zero]; exact W.zero_mem
        | add u v _ _ hu hv => rw [map_add, map_add]; exact W.add_mem hu hv
        | smul r u _ hu => rw [map_smul, map_smul]; exact W.smul_mem _ hu
      obtain ⟨d, hd⟩ := h x hx
      obtain ⟨v, hv, he⟩ := (mem_closedAugmentationSpan P).mp hd U
      have hm : F (∑ j, d j • (fun i => M i j)) ∈ W := by
        rw [map_sum]
        exact W.sum_mem fun j _ => by rw [map_smul]; exact W.smul_mem _ (projected_column_mem M U j)
      have hs := ha v hv
      unfold F at hs
      rw [he, map_sub, map_sub] at hs
      have ht := W.add_mem hs (mul_mem_matrixColumns (M.map (quotientEvaluation k U)) _ hm
        (l.map z).prod)
      change L (F x) - L (F _) + L (F _) ∈ W at ht
      rw [sub_add_cancel] at ht
      exact ht
  have hh' := hh (Nat.card C) [] le_rfl y hy
  simpa [F, W] using hh'

end B0188
