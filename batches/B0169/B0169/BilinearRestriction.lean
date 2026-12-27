module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import B0169.VanishingRestriction

@[expose] public section

namespace B0169

open Matrix Module Finset LinearMap

variable {E : Type*} [Field E] {X Y : Type*} [AddCommGroup X] [Module E X] [AddCommGroup Y]
  [Module E Y]

noncomputable def bilinearMatrix {p q : ℕ} (bX : Basis (Fin p) E X) (bY : Basis (Fin q) E Y)
    (β : X →ₗ[E] Y →ₗ[E] E) : Matrix (Fin p) (Fin q) E :=
  Matrix.of fun i j => β (bX i) (bY j)

theorem rank_bilinearMatrix {p q : ℕ} (bX : Basis (Fin p) E X) (bY : Basis (Fin q) E Y)
    (β : X →ₗ[E] Y →ₗ[E] E) : (bilinearMatrix bX bY β).rank = finrank E (range β) := by
  classical
  have e : LinearMap.toMatrix bX bY.dualBasis β = (bilinearMatrix bX bY β)ᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr]
    rfl
  rw [← Matrix.rank_transpose, ← e, Matrix.rank_eq_finrank_range_toLin _ bY.dualBasis bX,
    Matrix.toLin_toMatrix]

theorem bilinearMatrix_sum {p q k : ℕ} (bX : Basis (Fin p) E X) (bY : Basis (Fin q) E Y)
    (r : Fin k → E) (β : Fin k → X →ₗ[E] Y →ₗ[E] E) :
    bilinearMatrix bX bY (∑ l, r l • β l) = ∑ l, r l • bilinearMatrix bX bY (β l) := by
  ext i j
  simp [bilinearMatrix, Matrix.sum_apply, LinearMap.sum_apply]

theorem apply_equivFun_symm {p q : ℕ} (bX : Basis (Fin p) E X) (bY : Basis (Fin q) E Y)
    (β : X →ₗ[E] Y →ₗ[E] E) (c : Fin p → E) (c' : Fin q → E) :
    β (bX.equivFun.symm c) (bY.equivFun.symm c') = c ⬝ᵥ (bilinearMatrix bX bY β *ᵥ c') := by
  classical
  have h := dotProduct_toMatrix₂_mulVec (σ₁ := RingHom.id E) (σ₂ := RingHom.id E) bX bY β c c'
  have e : LinearMap.toMatrix₂ bX bY β = bilinearMatrix bX bY β := by
    ext i j
    simp [bilinearMatrix]
  rw [e] at h
  exact h.symm

noncomputable def colSpan {p d : ℕ} (bX : Basis (Fin p) E X) (P : Matrix (Fin p) (Fin d) E) :
    Submodule E X :=
  range (bX.equivFun.symm.toLinearMap ∘ₗ P.mulVecLin)

theorem finrank_colSpan {p d : ℕ} (bX : Basis (Fin p) E X) (P : Matrix (Fin p) (Fin d) E)
    (hP : LinearIndependent E P.col) : finrank E (colSpan bX P) = d := by
  rw [colSpan, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  exact bX.equivFun.symm.injective.comp (Matrix.mulVec_injective_iff.2 hP)

theorem dotProduct_transpose_mulVec {p d : ℕ} (P : Matrix (Fin p) (Fin d) E) (c : Fin d → E)
    (w : Fin p → E) : c ⬝ᵥ (Pᵀ *ᵥ w) = (P *ᵥ c) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem exists_vanishing_restriction_family [Fintype E] {E₃ : Type*} [Field E₃] [Fintype E₃]
    [Algebra E E₃] (hE₃ : finrank E E₃ = 3) {X Y : Type} [AddCommGroup X] [Module E X]
    [FiniteDimensional E X] [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y] {k : ℕ}
    (β : Fin k → X →ₗ[E] Y →ₗ[E] E) (v : ℕ)
    (hv : ∀ b : Fin k → E, finrank E (range (∑ l, b l • β l)) ≤ v) :
    ∃ (X' : Submodule E X) (Y' : Submodule E Y), finrank E X ≤ finrank E X' + 4 * v ∧
      finrank E Y ≤ finrank E Y' + 4 * v ∧ ∀ l, ∀ x ∈ X', ∀ y ∈ Y', β l x y = 0 := by
  classical
  let bX := Module.finBasis E X
  let bY := Module.finBasis E Y
  let Dm : Fin k → Matrix (Fin (finrank E X)) (Fin (finrank E Y)) E :=
    fun l => bilinearMatrix bX bY (β l)
  have hspec : ∀ b : Fin k → E, specialise Dm b = bilinearMatrix bX bY (∑ l, b l • β l) := by
    intro b
    rw [bilinearMatrix_sum]
    ext i j
    simp [specialise, Dm, Matrix.sum_apply]
  have hv' : ∀ b : Fin k → E, (specialise Dm b).rank ≤ v := by
    intro b
    rw [hspec, rank_bilinearMatrix]
    exact hv b
  obtain ⟨d₁, d₂, P₁, P₂, h1, h2, hc1, hc2, hz⟩ := exists_vanishing_restriction hE₃ v Dm hv'
  simp only [Fintype.card_fin] at hc1 hc2
  refine ⟨colSpan bX P₁, colSpan bY P₂, by rw [finrank_colSpan bX P₁ h1]; exact hc1,
    by rw [finrank_colSpan bY P₂ h2]; exact hc2, ?_⟩
  intro l x hx y hy
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Matrix.mulVecLin_apply]
  rw [apply_equivFun_symm, ← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  have h0 : P₁ᵀ * bilinearMatrix bX bY (β l) * P₂ = 0 := hz l
  rw [h0, Matrix.zero_mulVec, dotProduct_zero]

theorem exists_vanishing_restriction_submodule [Fintype E] {E₃ : Type*} [Field E₃]
    [Fintype E₃] [Algebra E E₃] (hE₃ : finrank E E₃ = 3) {X Y : Type} [AddCommGroup X]
    [Module E X] [FiniteDimensional E X] [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y]
    (D : Submodule E (X →ₗ[E] Y →ₗ[E] E)) (v : ℕ) (hD : ∀ β ∈ D, finrank E (range β) ≤ v) :
    ∃ (X' : Submodule E X) (Y' : Submodule E Y), finrank E X ≤ finrank E X' + 4 * v ∧
      finrank E Y ≤ finrank E Y' + 4 * v ∧ ∀ β ∈ D, ∀ x ∈ X', ∀ y ∈ Y', β x y = 0 := by
  classical
  have : FiniteDimensional E (X →ₗ[E] Y →ₗ[E] E) := Module.Finite.linearMap E E X _
  obtain ⟨k, β, hspan⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian D)
  have hmem : ∀ b : Fin k → E, ∑ l, b l • β l ∈ D := fun b => by
    rw [← hspan]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))
  obtain ⟨X', Y', h1, h2, h0⟩ :=
    exists_vanishing_restriction_family hE₃ β v fun b => hD _ (hmem b)
  refine ⟨X', Y', h1, h2, ?_⟩
  intro γ hγ x hx y hy
  rw [← hspan] at hγ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hγ
  simp [LinearMap.sum_apply, h0 _ x hx y hy]

end B0169
