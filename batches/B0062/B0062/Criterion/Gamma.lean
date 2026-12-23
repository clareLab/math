module

public import B0062.GroupRing
public import B0062.Group.FG
public import B0062.Elementary.FG
public import B0062.Elementary.PropT
public import GroupApproximation.Steinberg.ElementaryIndexPadding

@[expose] public section

namespace B0062

open Statements GroupApproximation GroupApproximation.ElementaryPadding Matrix Multiplicative

open scoped commutatorElement

noncomputable section

theorem padHom_apply_emb {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Ring R] (e : ι ↪ κ) (M : Matrix ι ι R) (i j : ι) : padHom e M (e i) (e j) = M i j := by
  have hi : (padEquiv e).symm (e i) = Sum.inl i :=
    (Equiv.symm_apply_eq _).mpr (padEquiv_inl e i).symm
  have hj : (padEquiv e).symm (e j) = Sum.inl j :=
    (Equiv.symm_apply_eq _).mpr (padEquiv_inl e j).symm
  rw [padHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj,
    Matrix.fromBlocks_apply₁₁]

theorem map_diagUnit {R S : Type*} [Ring R] [Ring S] {n : ℕ} (f : R →+* S) (d : Fin n → Rˣ) :
    elementaryMatrixUnitMap f (diagUnit d) = diagUnit fun i => Units.map (f : R →* S) (d i) := by
  apply Units.ext
  ext a b
  show f (Matrix.diagonal (fun i => (d i : R)) a b) =
    Matrix.diagonal (fun i => ((Units.map (f : R →* S) (d i) : Sˣ) : S)) a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab, map_zero]

section

variable (K : Type) [CommRing K]

abbrev EL4 : Subgroup (GL (Fin 4) (MonoidAlgebra K V)) :=
  elementaryGroup (Fin 4) (MonoidAlgebra K V)

def glPad : GL (Fin 3) (MonoidAlgebra K U) →* GL (Fin 4) (MonoidAlgebra K V) :=
  (padUnitHom Fin.castSuccEmb).comp (elementaryMatrixUnitMap (incl K))

def gammaHom : elementaryGroup (Fin 3) (MonoidAlgebra K U) →* EL4 K :=
  (elementaryPad Fin.castSuccEmb).comp (elementaryGroupMap (incl K))

abbrev Gam : Subgroup (EL4 K) := (gammaHom K).range

def czMat (z : Z) : GL (Fin 3) (MonoidAlgebra K U) := diagUnit fun _ => gUnit K (zU z)

end

variable {K : Type} [CommRing K]

theorem glPad_apply_emb (M : GL (Fin 3) (MonoidAlgebra K U)) (a b : Fin 3) :
    ((glPad K M : GL (Fin 4) (MonoidAlgebra K V)) : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K V))
      (Fin.castSuccEmb a) (Fin.castSuccEmb b) =
      incl K ((M : Matrix (Fin 3) (Fin 3) (MonoidAlgebra K U)) a b) := by
  show padHom Fin.castSuccEmb ((incl K).mapMatrix (M : Matrix (Fin 3) (Fin 3) (MonoidAlgebra K U)))
    (Fin.castSuccEmb a) (Fin.castSuccEmb b) = _
  rw [padHom_apply_emb, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem glPad_elementaryUnit (i j : Fin 3) (h : i ≠ j) (r : MonoidAlgebra K U) :
    glPad K (elementaryUnit i j h r) =
      elementaryUnit (Fin.castSuccEmb i) (Fin.castSuccEmb j) (Fin.castSuccEmb.injective.ne h)
        (incl K r) := by
  rw [glPad, MonoidHom.comp_apply, elementaryMatrixUnitMap_elementaryUnit,
    padUnitHom_elementaryUnit]

theorem czMat_mem (z : Z) : czMat K z ∈ elementaryGroup (Fin 3) (MonoidAlgebra K U) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h : gUnit K (zU (v : Z)) =
      ⁅gUnit K (ι₀ (vHom (ofAdd v))), gUnit K (ι₀ (tHom (ofAdd (1 : D))))⁆ := by
    have h1 := commutator_vHom_tHom v 1
    rw [one_smul] at h1
    simp only [gUnit]
    rw [← map_commutatorElement, ← map_commutatorElement, h1]
    rfl
  rw [czMat, h]
  exact scalar_commutator_mem _ _

theorem czMat_add (z z' : Z) : czMat K (z + z') = czMat K z * czMat K z' := by
  simp only [czMat]
  rw [diagUnit_mul, zU_add]
  congr 1
  funext _
  simp only [Pi.mul_apply, gUnit, map_mul]

theorem czMat_zero : czMat K 0 = 1 := by
  simp only [czMat, zU_zero, gUnit, map_one]
  exact diagUnit_one

theorem czMat_comm (z : Z) (M : GL (Fin 3) (MonoidAlgebra K U)) :
    M * czMat K z = czMat K z * M := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, czMat, diagUnit_val]
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, gUnit_val]
  exact (MonoidAlgebra.of_commute (R := K) (fun u => zU_central z u) _).eq.symm

theorem czMat_apply_self (z : Z) (a : Fin 3) :
    ((czMat K z : GL (Fin 3) (MonoidAlgebra K U)) : Matrix (Fin 3) (Fin 3) (MonoidAlgebra K U))
      a a = MonoidAlgebra.of K U (zU z) := by
  rw [czMat, diagUnit_val, Matrix.diagonal_apply_eq, gUnit_val]

section

variable (K)

def cz (z : Z) : Gam K :=
  ⟨gammaHom K ⟨czMat K z, czMat_mem z⟩, MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩

end

theorem cz_val (z : Z) :
    (((cz K z : Gam K) : EL4 K) : GL (Fin 4) (MonoidAlgebra K V)) = glPad K (czMat K z) := rfl

theorem cz_add (z z' : Z) : cz K (z + z') = cz K z * cz K z' := by
  apply Subtype.ext
  apply Subtype.ext
  show glPad K (czMat K (z + z')) = glPad K (czMat K z) * glPad K (czMat K z')
  rw [czMat_add, map_mul]

theorem cz_zero : cz K 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  show glPad K (czMat K 0) = 1
  rw [czMat_zero, map_one]

theorem cz_neg (z : Z) : cz K (-z) = (cz K z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cz_add, neg_add_cancel, cz_zero]

theorem cz_sub (z z' : Z) : cz K (z - z') = cz K z * (cz K z')⁻¹ := by
  rw [sub_eq_add_neg, cz_add, cz_neg]

theorem cz_mem_center (z : Z) : cz K z ∈ Subgroup.center (Gam K) := by
  rw [Subgroup.mem_center_iff]
  rintro ⟨g, hg⟩
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hg
  apply Subtype.ext
  apply Subtype.ext
  show glPad K x * glPad K (czMat K z) = glPad K (czMat K z) * glPad K x
  rw [← map_mul, ← map_mul, czMat_comm]

theorem cz_injective [Nontrivial K] : Function.Injective (cz K) := by
  intro z z' h
  have h1 := congrArg (fun g : Gam K => (((g : EL4 K) : GL (Fin 4) (MonoidAlgebra K V)) :
    Matrix (Fin 4) (Fin 4) (MonoidAlgebra K V)) (Fin.castSuccEmb 0) (Fin.castSuccEmb 0)) h
  rw [cz_val, cz_val, glPad_apply_emb, glPad_apply_emb, czMat_apply_self, czMat_apply_self,
    incl_of, incl_of] at h1
  exact zU_injective (SemidirectProduct.inl_injective (MonoidAlgebra.of_injective h1))

theorem j_sq : cz K j₀ * cz K j₀ = 1 := by
  rw [← cz_add, j₀_add_j₀, cz_zero]

theorem j_ne_one [Nontrivial K] : cz K j₀ ≠ 1 := by
  rw [← cz_zero]
  exact fun h => j₀_ne_zero (cz_injective h)

instance gam_infinite [Nontrivial K] : Infinite (Gam K) :=
  Infinite.of_injective (fun n : ℤ => cz K (n • a₀)) fun n n' h => by
    have h1 : n • a₀ = n' • a₀ := cz_injective h
    have h2 : (n - n') • a₀ = 0 := by
      rw [sub_zsmul, h1]
      abel
    exact sub_eq_zero.mp (zsmul_a₀_eq_zero h2)

theorem gam_kazhdanPair (hR : IsFinitelyGeneratedRing (MonoidAlgebra K U)) :
    Nonempty (SoficGroups.KazhdanPair.{0, 0} (Gam K)) :=
  kazhdanPair_of_hasPropertyT (hasPropertyT_elementaryGroup hR (le_refl 3)
    (gammaHom K).rangeRestrict (MonoidHom.rangeRestrict_surjective _))

theorem gam_fg (hR : IsFinitelyGeneratedRing (MonoidAlgebra K U)) :
    ∃ S₀ : Finset (Gam K), Subgroup.closure (S₀ : Set (Gam K)) = ⊤ :=
  have := elementaryGroup_fg hR (le_refl 3)
  Group.isMulFG_iff.mp (Group.fg_of_surjective (MonoidHom.rangeRestrict_surjective (gammaHom K)))

end

end B0062
