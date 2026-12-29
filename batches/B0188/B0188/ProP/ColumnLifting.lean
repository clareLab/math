module

public import B0188.ProP.AugmentationRelation
public import B0188.ProP.FiniteQuotient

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

theorem exists_column_lift (y : Fin a → A)
    (hy : ∀ U, projectedColumn U k a y ∈ columnImage M U) :
    ∃ z : Fin c → A, ∀ i, ∑ j, M i j * z j = y i := by
  classical
  have ha (U : OpenNormalSubgroup G) : ∃ z : Fin c → A, ∀ i,
      quotientEvaluation k U (∑ j, M i j * z j) = quotientEvaluation k U (y i) := by
    obtain ⟨v, hv⟩ := hy U
    obtain ⟨X, hX⟩ := exists_map_quotientEvaluation U
      (Matrix.of fun j (_ : Fin 1) => v j)
    have hx (j : Fin c) : quotientEvaluation k U (X j 0) = v j :=
      congrFun (congrFun hX j) 0
    refine ⟨fun j => X j 0, fun i => ?_⟩
    have hh := congrFun hv i
    rw [matrixColumns_apply] at hh
    simp only [map_sum, map_mul, hx]
    exact hh
  choose z hz using ha
  let _ : Nonempty (OpenNormalSubgroup G) :=
    ⟨⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup G).Normal⟩⟩
  let F : Filter (OpenNormalSubgroup G) := atBot
  have hn : ¬ ∀ᶠ _ in F, (1 : k) = 0 := fun h => one_ne_zero h.exists.choose_spec
  obtain ⟨φ, hφ, hφ'⟩ := exists_linearForm_of_not_eventually_zero (fun _ => (1 : k)) hn
  let t := φ (fun _ => 1)
  have ht : t ≠ 0 := hφ
  let w := fun j => completedLimit φ (fun U => z U j)
  refine ⟨fun j => t⁻¹ • w j, fun i => ?_⟩
  have hh : completedLimit φ (fun U => (∑ j, M i j * z U j) - y i) = 0 := by
    refine completedLimit_eq_zero φ hφ' _ fun U => (eventually_le_atBot U).mono fun V h => ?_
    rw [map_sub, sub_eq_zero]
    exact quotientEvaluation_eq_of_le h (hz V i)
  rw [completedLimit_sub, sub_eq_zero, completedLimit_sum φ Finset.univ
    (fun j U => M i j * z U j)] at hh
  have hc : completedLimit φ (fun _ => y i) = t • y i := by
    simpa only [one_smul] using completedLimit_smul φ (y i) (fun _ => (1 : k))
  have hm (j : Fin c) : M i j * w j = completedLimit φ (fun U => M i j * z U j) :=
    (IsQuotientContinuous.mulLeft (M i j)).completedLimit_map φ (fun U => z U j)
  simp only [mul_smul_comm, ← Finset.smul_sum, hm, hh, hc, inv_smul_smul₀ ht]

end B0188
