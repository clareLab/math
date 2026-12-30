module

public import B0193.Statements.Main
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

public section

namespace B0193

open Submodule IsLocalRing

theorem integral_basis : Statements.IntegralBasis := by
  intro p d hp a
  let R := PadicInt p
  let v : Fin d → Fin d → R := fun i => Pi.single i 1 + (p : R) • a i
  have hs : (⊤ : Submodule R (Fin d → R)) ≤ span R (Set.range v) := by
    refine le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal R).ge ?_
    have h := (Pi.basisFun R (Fin d)).span_eq
    refine h.ge.trans (span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    have h₁ := subset_span (R := R) (Set.mem_range_self (f := v) i)
    have h₂ : (p : R) • a i ∈ maximalIdeal R • (⊤ : Submodule R (Fin d → R)) :=
      smul_mem_smul PadicInt.p_nonunit mem_top
    exact mem_sup.mpr ⟨v i, h₁, _, neg_mem h₂, add_neg_cancel_right _ _⟩
  have he : Fintype.card (Fin d) = Module.finrank R (Fin d → R) :=
    (Module.finrank_fintype_fun_eq_card R).symm
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hs he, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact fun _ => rfl

end B0193
