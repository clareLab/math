module

public import B0207.Base.CStar.Ultraproduct
public import B0207.Base.Main.Reductions
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import B0207.Base.Main.Lattice

@[expose] public section

namespace B0207

open Filter Statements ComplexConjugate
open scoped ENNReal

def HeisenbergCarnotNoDualEmbedding : Prop :=
  ∀ (A : Type) [NonUnitalCStarAlgebra A] (f : HeisenbergAlgebra → StrongDual ℂ A) (D : ℝ),
    ¬ HasDistortionLE (carnotCaratheodoryDist HeisenbergAlgebra.stratification) (‖·‖) Set.univ f D

def HeisenbergCarnotNoSelfAdjointDualEmbedding : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (f : HeisenbergAlgebra → StrongDual ℂ B),
    (∀ x b, f x (star b) = conj (f x b)) → ∀ D : ℝ,
      ¬ HasDistortionLE (carnotCaratheodoryDist HeisenbergAlgebra.stratification) (‖·‖) Set.univ
        f D

theorem heisenbergCarnotNoDualEmbedding_of_heisenbergCarnotNoSelfAdjointDualEmbedding
    (h : HeisenbergCarnotNoSelfAdjointDualEmbedding) : HeisenbergCarnotNoDualEmbedding := by
  intro A _ f D hf
  have hg := hf.map (fun ℓ => selfAdjointDual (unitizationDual ℓ))
    (fun ℓ ℓ' => by rw [unitizationDual_sub, selfAdjointDual_sub])
    one_pos (by norm_num : (0 : ℝ) ≤ 4)
    (fun ℓ => by
      rw [one_mul]
      exact (norm_le_norm_unitizationDual ℓ).trans (norm_le_norm_selfAdjointDual _))
    (fun ℓ => (norm_selfAdjointDual_le _).trans (by
      linarith [norm_unitizationDual_le ℓ]))
  exact h (Unitization ℂ A × Unitization ℂ A) _ (fun x b => selfAdjointDual_star _ b) _ hg

theorem heisenbergFiniteObstruction_of_heisenbergCarnotNoDualEmbedding
    (h : HeisenbergCarnotNoDualEmbedding) : HeisenbergFiniteObstruction := by
  classical
  intro D
  by_contra hcon
  push Not at hcon
  choose A inst f hf using hcon
  have hS : ∀ x : HeisenbergAlgebra, ∀ᶠ E : Finset HeisenbergAlgebra in
      ((Ultrafilter.of atTop : Ultrafilter (Finset HeisenbergAlgebra)) :
        Filter (Finset HeisenbergAlgebra)), x ∈ (E : Set HeisenbergAlgebra) :=
    fun x => Eventually.mono (Ultrafilter.of_le atTop (eventually_ge_atTop {x}))
      fun E (hE : {x} ⊆ E) => Finset.mem_coe.2 (Finset.singleton_subset_iff.1 hE)
  obtain ⟨F, hF⟩ := exists_hasDistortionLE_univ (Ultrafilter.of atTop)
    (fun E : Finset HeisenbergAlgebra => (E : Set HeisenbergAlgebra)) hS
    (carnotCaratheodoryDist HeisenbergAlgebra.stratification) D f hf
  exact h (lp A ∞) F D hF

theorem heisenbergBallsDualDistortion_of_heisenbergCarnotNoDualEmbedding
    (h : HeisenbergCarnotNoDualEmbedding) : HeisenbergBallsDualDistortion :=
  heisenbergBallsDualDistortion_of_heisenbergFiniteObstruction
    (heisenbergFiniteObstruction_of_heisenbergCarnotNoDualEmbedding h)

end B0207
