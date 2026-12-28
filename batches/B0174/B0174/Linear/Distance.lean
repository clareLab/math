module

public import B0174.Linear.Filtration
public import B0174.Linear.Basic

@[expose] public section

namespace B0174

open Module B0038 Statements

noncomputable section

variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]

theorem expansion_eq_defect [FiniteDimensional k V] (B : Module.End k V) (W : Submodule k V) :
    expansion B W = defect B W := by
  have h := defect_add_finrank B W
  unfold expansion
  omega

theorem finrank_inf_le_left (U W : Submodule k V) [FiniteDimensional k V] :
    finrank k ↥(U ⊓ W) ≤ finrank k U :=
  Submodule.finrank_mono inf_le_left

theorem finrank_inf_le_right (U W : Submodule k V) [FiniteDimensional k V] :
    finrank k ↥(U ⊓ W) ≤ finrank k W :=
  Submodule.finrank_mono inf_le_right

theorem symDim_eq [FiniteDimensional k V] (U W : Submodule k V) :
    (symDim U W : ℤ) = finrank k U + finrank k W - 2 * finrank k ↥(U ⊓ W) := by
  have h1 := finrank_inf_le_left U W
  have h2 := finrank_inf_le_right U W
  unfold symDim
  omega

theorem finrank_sub_le_symDim [FiniteDimensional k V] (U W : Submodule k V) :
    finrank k U ≤ finrank k W + symDim U W ∧ finrank k W ≤ finrank k U + symDim U W := by
  have h1 := finrank_inf_le_left U W
  have h2 := finrank_inf_le_right U W
  unfold symDim
  omega

theorem symDim_comm [FiniteDimensional k V] (U W : Submodule k V) : symDim U W = symDim W U := by
  unfold symDim
  rw [inf_comm]
  omega

theorem defect_le_defect_add_symDim [FiniteDimensional k V] (B : Module.End k V)
    (U W : Submodule k V) : defect B U ≤ defect B W + symDim U W := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (U ⊓ W)
  set C := C' ⊓ U with hC
  have hU : U ⊓ W ⊔ C = U := by
    rw [hC, ← sup_inf_assoc_of_le C' (inf_le_left : U ⊓ W ≤ U), hC'.sup_eq_top, top_inf_eq]
  have hdisj : U ⊓ W ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ U ⊓ W ⊓ C' := ⟨hx.1, hx.2.1⟩
    rw [hC'.inf_eq_bot] at this
    exact this
  have hdimC : finrank k ↥(U ⊓ W) + finrank k C = finrank k U := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) C
    rw [hU, hdisj, finrank_bot] at this
    omega
  have hle : U ⊔ U.map B ≤ (W ⊔ W.map B) ⊔ (C ⊔ C.map B) := by
    refine sup_le ?_ ?_
    · rw [← hU]
      exact sup_le ((inf_le_right.trans le_sup_left).trans le_sup_left)
        (le_sup_left.trans le_sup_right)
    · rw [← hU, Submodule.map_sup]
      exact sup_le ((Submodule.map_mono inf_le_right).trans (le_sup_right.trans le_sup_left))
        (le_sup_right.trans le_sup_right)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (W ⊔ W.map B) (C ⊔ C.map B)
  have h3 := Submodule.finrank_add_le_finrank_add_finrank C (C.map B)
  have h4 := Submodule.finrank_map_le B C
  have hU' := defect_add_finrank B U
  have hW' := defect_add_finrank B W
  have hs := finrank_inf_le_right U W
  unfold symDim
  omega

end

end B0174
