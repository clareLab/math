module

public import B0037.HomKer
public import Mathlib.Basic.Finite.Sigma

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w w₂

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

section Finite

variable [Finite K]

instance finite_carrier (M : FinMod.{u, v, w} K R) : Finite M.carrier :=
  Module.finite_of_finite K

variable {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R)

abbrev JointIdx (U : ∀ c, Submodule K (A c).carrier) := Σ c, ↥(U c)

instance finite_jointIdx_fiber (U : ∀ c, Submodule K (A c).carrier) (c : Fin t) :
    Finite ↥(U c) :=
  Subtype.finite

instance (U : ∀ c, Submodule K (A c).carrier) : Fintype (JointIdx A U) := Fintype.ofFinite _

abbrev JointMod (U : ∀ c, Submodule K (A c).carrier) := ∀ p : JointIdx A U, (A p.1).carrier

def jointElt (U : ∀ c, Submodule K (A c).carrier) : JointMod A U := fun p => (p.2 : (A p.1).carrier)

theorem jointImage_eq_range (U : ∀ c, Submodule K (A c).carrier) (Y : FinMod.{u, v, w₂} K R) :
    jointImage A U Y = LinearMap.range (evalAt K R Y.carrier (jointElt A U)) := by
  classical
  apply le_antisymm
  · refine iSup_le fun c => iSup_le fun f => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f ∘ₗ LinearMap.proj (⟨c, ⟨x, hx⟩⟩ : JointIdx A U), rfl⟩
  · rintro _ ⟨g, rfl⟩
    rw [evalAt_apply, ← Finset.univ_sum_single (jointElt A U), map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    have hmem : g (Pi.single p (jointElt A U p)) ∈ (U p.1).map
        ((g ∘ₗ LinearMap.single R (fun q : JointIdx A U => (A q.1).carrier) p).restrictScalars K) :=
      ⟨jointElt A U p, p.2.2, rfl⟩
    exact Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem _ hmem)

variable [FiniteDimensional K R]

def homRankMat (U : ∀ c, Submodule K (A c).carrier) :
    Matrix (Fin (finrank K R) × Fin (finrank K (JointMod A U))) (Fin (finrank K (JointMod A U)))
      R :=
  homMat (Module.finBasis K R)
    (structConsts (Module.finBasis K R) (Module.finBasis K (JointMod A U)))

def jointRankMat (U : ∀ c, Submodule K (A c).carrier) :
    Matrix ((Fin (finrank K R) × Fin (finrank K (JointMod A U))) ⊕ Fin 1)
      (Fin (finrank K (JointMod A U))) R :=
  Matrix.fromRows (homRankMat A U) (coordRow R (Module.finBasis K (JointMod A U)) (jointElt A U))

theorem finrank_jointImage (U : ∀ c, Submodule K (A c).carrier) (Y : FinMod.{u, v, w₂} K R) :
    finrank K (jointImage A U Y) + rankOn K Y.carrier (homRankMat A U) =
      rankOn K Y.carrier (jointRankMat A U) := by
  rw [jointImage_eq_range]
  exact finrank_range_evalAt _ _ _

theorem finrank_jointImage_real (U : ∀ c, Submodule K (A c).carrier) (Y : FinMod.{u, v, w₂} K R)
    (hY : 0 < Y.dim) :
    (finrank K (jointImage A U Y) : ℝ) =
      Y.dim * (normRank Y (toMat (jointRankMat A U)) - normRank Y (toMat (homRankMat A U))) := by
  have hd : (Y.dim : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  rw [normRank_toMat, normRank_toMat, ← sub_div, mul_div_cancel₀ _ hd, ← finrank_jointImage A U Y]
  push_cast
  ring

end Finite

end

end B0037
