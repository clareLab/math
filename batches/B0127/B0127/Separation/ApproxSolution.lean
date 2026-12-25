module

public import B0127.Separation.MatrixModel
public import B0127.Separation.Realization
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace B0127

open B0060 B0060.Statements B0060.BI
  B0060.Statements.BI Statements Filter Topology
open scoped ComplexOrder

universe u

theorem CoordinateMap.proj_one {ι : Type u} {d : ι → ℕ} {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (κ : CoordinateMap d A) (U : Ultrafilter ι) :
    κ.proj U 1 = 1 :=
  map_one _

abbrev levelSize (i : ULift.{u} ℕ) : ℕ := Fintype.card (Points i.down × Points i.down)

instance levelSize.neZero (i : ULift.{u} ℕ) : NeZero (levelSize i) :=
  ⟨Fintype.card_ne_zero⟩

noncomputable def levelUltrafilter : Ultrafilter (ULift.{u} ℕ) :=
  (hyperfilter ℕ).map ULift.up

noncomputable def levelFamily (v : KBase) : (i : ULift.{u} ℕ) → Mat (levelSize i) :=
  fun i => reindexStarAlgHom _ (matRep i.down v)

theorem levelFamily_bdd (v : KBase) : IsBoundedFamily (levelFamily.{u} v) := by
  refine ⟨1, fun i => norm_le_one_of_star_mul_self ?_⟩
  have h := matRep_sa_sq (m := i.down) v
  show star (reindexStarAlgHom _ (matRep i.down v)) * reindexStarAlgHom _ (matRep i.down v) = 1
  rw [← map_star, ← map_mul, h.1.star_eq, h.2, map_one]

noncomputable def levelGen (v : KBase) : Linfty levelSize.{u} :=
  ((linftyCoordinateMap levelSize).surjective _ (levelFamily_bdd v)).choose

theorem hom_levelGen (v : KBase) :
    (linftyCoordinateMap levelSize.{u}).hom (levelGen v) = levelFamily v :=
  ((linftyCoordinateMap levelSize).surjective _ (levelFamily_bdd v)).choose_spec

noncomputable def ultraGen (v : KBase) : Ultraproduct levelUltrafilter.{u} levelSize.{u} :=
  (linftyCoordinateMap levelSize).proj levelUltrafilter (levelGen v)

theorem proj_eq_of_hom_eq {a b : Linfty levelSize.{u}}
    (h : (linftyCoordinateMap levelSize).hom a = (linftyCoordinateMap levelSize).hom b) :
    (linftyCoordinateMap levelSize).proj levelUltrafilter a =
      (linftyCoordinateMap levelSize).proj levelUltrafilter b := by
  rw [CoordinateMap.proj_eq_iff, h, sub_self]
  exact isNullAlong_zero

theorem ultraGen_sa (v : KBase) : IsSelfAdjoint (ultraGen.{u} v) := by
  show star _ = _
  rw [ultraGen, ← map_star]
  refine proj_eq_of_hom_eq ?_
  rw [map_star, hom_levelGen]
  funext i
  simp only [Pi.star_apply, levelFamily, ← map_star, (matRep_sa_sq (m := i.down) v).1.star_eq]

theorem ultraGen_sq (v : KBase) : ultraGen.{u} v * ultraGen v = 1 := by
  rw [ultraGen, ← map_mul,
    ← CoordinateMap.proj_one (linftyCoordinateMap levelSize) levelUltrafilter]
  refine proj_eq_of_hom_eq ?_
  rw [map_mul, map_one, hom_levelGen]
  funext i
  simp only [Pi.mul_apply, Pi.one_apply, levelFamily, ← map_mul,
    (matRep_sa_sq (m := i.down) v).2, map_one]

theorem ultraGen_commute {v₁ v₂ : KBase} (h : ∀ m : ℕ, Commute (matRep m v₁) (matRep m v₂)) :
    Commute (ultraGen.{u} v₁) (ultraGen v₂) := by
  show _ * _ = _ * _
  rw [ultraGen, ultraGen, ← map_mul, ← map_mul]
  refine proj_eq_of_hom_eq ?_
  rw [map_mul, map_mul, hom_levelGen, hom_levelGen]
  funext i
  simp only [Pi.mul_apply, levelFamily, ← map_mul, (h i.down).eq]

theorem ultraGen_mul_mul {u₁ u₂ u₃ : KBase} {x : Ultraproduct levelUltrafilter.{u} levelSize.{u}}
    {y : Linfty levelSize.{u}} (hx : x = (linftyCoordinateMap levelSize).proj levelUltrafilter y)
    (h : ∀ i : ULift.{u} ℕ, reindexStarAlgHom _
      (matRep i.down u₁ * matRep i.down u₂ * matRep i.down u₃) =
        (linftyCoordinateMap levelSize).hom y i) :
    ultraGen u₁ * ultraGen u₂ * ultraGen u₃ = x := by
  rw [hx, ultraGen, ultraGen, ultraGen, ← map_mul, ← map_mul]
  refine proj_eq_of_hom_eq ?_
  rw [map_mul, map_mul, hom_levelGen, hom_levelGen, hom_levelGen]
  funext i
  simp only [Pi.mul_apply, levelFamily, ← map_mul, h i]

theorem ultraGen_commutingTriple {u₁ u₂ u₃ : KBase}
    (h : ∀ m : ℕ, CommutingTriple (matRep m u₁) (matRep m u₂) (matRep m u₃) 1) :
    CommutingTriple (ultraGen.{u} u₁) (ultraGen u₂) (ultraGen u₃) 1 := by
  refine ⟨ultraGen_commute fun m => (h m).ab, ultraGen_commute fun m => (h m).ac,
    ultraGen_commute fun m => (h m).bc, ?_⟩
  refine ultraGen_mul_mul
    (CoordinateMap.proj_one (linftyCoordinateMap levelSize) levelUltrafilter).symm fun i => ?_
  simp only [(h i.down).prod, map_one, Pi.one_apply]

theorem ultraGen_conj (κ : Fin 11) (h10 : κ ≠ 10) :
    ultraGen.{u} (conjI κ) * ultraGen (conjJ κ) * ultraGen (conjI κ) = signedK ultraGen κ := by
  have h := fun m => matRep_conj (m := m) κ h10
  by_cases h4 : κ = 4
  · rw [signedK, ite_eq_left h4]
    refine ultraGen_mul_mul (map_neg _ _).symm fun i => ?_
    have hi := h i.down
    rw [signedK, ite_eq_left h4] at hi
    simp only [hi, map_neg, hom_levelGen, Pi.neg_apply, levelFamily]
  · rw [signedK, ite_eq_right h4]
    refine ultraGen_mul_mul rfl fun i => ?_
    have hi := h i.down
    rw [signedK, ite_eq_right h4] at hi
    simp only [hi, hom_levelGen, levelFamily]

theorem tendsto_levelUltrafilter {g : ULift.{u} ℕ → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ i, g i ≤ 2 / ((i.down : ℝ) + 1)) :
    Tendsto g (levelUltrafilter : Filter (ULift.{u} ℕ)) (𝓝 0) := by
  rw [levelUltrafilter, Ultrafilter.coe_map, tendsto_map'_iff]
  have h1 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2 := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun n => ?_
    simp
  have h3 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    h1.mono_left (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
  exact squeeze_zero (fun n => hg0 _) (fun n => hg _) h3

theorem ultraGen_k11 :
    ultraGen.{u} .h₁ * ultraGen .q * ultraGen .h₁ = ultraGen .w := by
  rw [ultraGen, ultraGen, ultraGen, ← map_mul, ← map_mul, CoordinateMap.proj_eq_iff, map_mul,
    map_mul, hom_levelGen, hom_levelGen, hom_levelGen, isNullAlong_iff]
  refine tendsto_levelUltrafilter (fun i => hsNormSq_nonneg _) fun i => ?_
  have h := hsNormSq_k11_le (m := i.down)
  rw [map_sub, map_mul, map_mul] at h
  exact h

theorem ultraGen_krelations : KRelations ultraGen.{u} := by
  refine ⟨ultraGen_sa, ultraGen_sq,
    fun l => ultraGen_commutingTriple fun m => matRep_lin (m := m) l, fun κ => ?_⟩
  by_cases h10 : κ = 10
  · subst h10
    rw [signedK, ite_eq_right (show ¬ (10 : Fin 11) = 4 by decide)]
    exact ultraGen_k11
  · exact ultraGen_conj κ h10

theorem solvable_qa_systemK : SolvableIn qaModel.{u} systemK :=
  solvable_qa_of_krelations (ultraproduct_qaModel levelUltrafilter levelSize) ultraGen_krelations
    fun κ => ultraGen_commute fun m => matRep_comm (m := m) κ

theorem fin_dim_approx_separation :
    ∃ I : ConstraintSystem, SolvableIn qaModel.{u} I ∧ ¬ SolvableIn finDimModel.{u} I ∧
      ∀ (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) (orac : Bool),
        HasGadget finDimModel.{u} orac (BI.B I e) ∧ ¬ HasGadget qaModel.{u} orac (BI.B I e) :=
  ⟨systemK, solvable_qa_systemK, not_solvable_finDim_systemK, fun e orac =>
    ⟨hasGadget_of_not_solvable .finDim not_solvable_finDim_systemK e orac,
      not_hasGadget_of_solvable_qa solvable_qa_systemK e orac⟩⟩

end B0127
