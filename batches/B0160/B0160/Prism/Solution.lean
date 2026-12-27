module

public import B0160.Prism.Orientation
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0160

open B0074 B0074.Statements

def indicatorZero : Fin (6 + 6) → ℤ := fun v => if v = 0 then 1 else 0

variable {G : Type*} [Group G] {N : ℕ} {x : Fin (9 + 9 + 6) → G} {J : G}

theorem commute_inEdge_of_isGroupSolution (hs : IsGroupSolution N prismMatrix indicatorZero x J)
    (v : Fin (6 + 6)) : Commute (x (inEdge 0 v)) (x (inEdge 1 v)) :=
  hs.comm v _ _ (by rw [prismMatrix_inEdge]; decide) (by rw [prismMatrix_inEdge]; decide)

theorem commute_outEdge_of_isGroupSolution (hs : IsGroupSolution N prismMatrix indicatorZero x J)
    (v : Fin (6 + 6)) : Commute (x (outEdge 0 v)) (x (outEdge 1 v)) :=
  hs.comm v _ _ (by rw [prismMatrix_outEdge]; decide) (by rw [prismMatrix_outEdge]; decide)

theorem vertex_relation_of_isGroupSolution (hs : IsGroupSolution N prismMatrix indicatorZero x J)
    (v : Fin (6 + 6)) :
    x (inEdge 0 v) * x (inEdge 1 v) =
      J ^ indicatorZero v * (x (outEdge 0 v) * x (outEdge 1 v)) := by
  have hcomm : ∀ g g', Commute (x g ^ prismMatrix v g) (x g' ^ prismMatrix v g') := by
    intro g g'
    by_cases hI : prismMatrix v g = 0
    · rw [hI, zpow_zero]
      exact Commute.one_left _
    by_cases hI' : prismMatrix v g' = 0
    · rw [hI', zpow_zero]
      exact Commute.one_right _
    exact (hs.comm v g g' hI hI').zpow_zpow _ _
  have hrow := hs.row v
  rw [((perm_edgesAt v).map fun g => x g ^ prismMatrix v g).prod_eq'
    (List.pairwise_map.2 (List.pairwise_of_forall hcomm)), List.map_append,
    List.prod_append] at hrow
  have hrest : (((List.finRange (9 + 9 + 6)).filter fun g => g ∉ edgesAt v).map
      fun g => x g ^ prismMatrix v g).prod = 1 := by
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    have hg' : g ∉ edgesAt v := by simpa using (List.mem_filter.1 hg).2
    rw [prismMatrix_eq_zero v g hg', zpow_zero]
  rw [hrest, mul_one] at hrow
  simp only [edgesAt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    prismMatrix_inEdge, prismMatrix_outEdge, zpow_one, zpow_neg] at hrow
  calc x (inEdge 0 v) * x (inEdge 1 v) = x (inEdge 0 v) * (x (inEdge 1 v) *
        ((x (outEdge 0 v))⁻¹ * ((x (outEdge 1 v))⁻¹ * 1))) *
          (x (outEdge 1 v) * x (outEdge 0 v)) := by group
    _ = J ^ indicatorZero v * (x (outEdge 1 v) * x (outEdge 0 v)) := by rw [hrow]
    _ = J ^ indicatorZero v * (x (outEdge 0 v) * x (outEdge 1 v)) := by
        rw [(commute_outEdge_of_isGroupSolution hs v).eq]

theorem exists_prism_matrices {K : Type*} [CommRing K] (N : ℕ) [NeZero N] {ζ : K}
    (hζ : ζ ^ N = 1) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (U : Fin (9 + 9 + 6) → Matrix D D K), (∀ g, U g ^ N = 1) ∧
        (∀ v, Commute (U (inEdge 0 v)) (U (inEdge 1 v))) ∧
          (∀ v, Commute (U (outEdge 0 v)) (U (outEdge 1 v))) ∧
            ∀ v, U (inEdge 0 v) * U (inEdge 1 v) =
              (ζ ^ ((indicatorZero v : ℤ) : ZMod N).val • 1) *
                (U (outEdge 0 v) * U (outEdge 1 v)) := by
  obtain ⟨D, _, _, _, X, hX⟩ := exists_prism_permutation_solution (m := N)
    ⟨k33Tail, k33Head, k33_isSimple, k33_triangleFree, k33_three_le_degree⟩ orientation
    indicatorZero
  have hU := hX.centralizer_shift.map
    (monomialHom (K := K) (D := D) hζ).toHomUnits
  have key : ∀ {y : Fin (9 + 9 + 6) → (Matrix D D K)ˣ} {I : (Matrix D D K)ˣ},
      IsGroupSolution N prismMatrix indicatorZero y I →
      (∀ v, ((I ^ indicatorZero v : (Matrix D D K)ˣ) : Matrix D D K) =
        ζ ^ ((indicatorZero v : ℤ) : ZMod N).val • 1) →
      ∃ U : Fin (9 + 9 + 6) → Matrix D D K, (∀ g, U g ^ N = 1) ∧
        (∀ v, Commute (U (inEdge 0 v)) (U (inEdge 1 v))) ∧
          (∀ v, Commute (U (outEdge 0 v)) (U (outEdge 1 v))) ∧
            ∀ v, U (inEdge 0 v) * U (inEdge 1 v) =
              (ζ ^ ((indicatorZero v : ℤ) : ZMod N).val • 1) *
                (U (outEdge 0 v) * U (outEdge 1 v)) := by
    intro y I hy hI
    refine ⟨fun g => (y g : Matrix D D K), fun g => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
    · rw [← Units.val_pow_eq_pow_val, hy.pow_x, Units.val_one]
    · exact (commute_inEdge_of_isGroupSolution hy v).map (Units.coeHom (Matrix D D K))
    · exact (commute_outEdge_of_isGroupSolution hy v).map (Units.coeHom (Matrix D D K))
    · rw [← hI v, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        vertex_relation_of_isGroupSolution hy v]
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ := key hU fun v => by
    rw [← map_zpow, MonoidHom.coe_toHomUnits, monomialHom_apply, Subgroup.coe_zpow]
    change monomialMatrix ζ (shift D N ^ indicatorZero v) = _
    rw [shift_zpow, monomialMatrix_shiftHom, toAdd_ofAdd]
  exact ⟨D, inferInstance, inferInstance, inferInstance, U, hU1, hU2, hU3, hU4⟩

end B0160
