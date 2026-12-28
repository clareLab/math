module

public import B0174.Algebra.Invertible
public import B0174.Algebra.Localization
public import B0174.Rational.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

variable {p : ℕ} [Fact p.Prime] {s h N : ℕ}

abbrev GradedSpace (p : ℕ) [Fact p.Prime] (s : ℕ) := Monomial → Fin s × Fin (planeDim p) → ℂ

def baseOperator (p : ℕ) [Fact p.Prime] (s h : ℕ) {c : ℕ} (i : Fin c) :
    Module.End ℂ (GradedSpace p s) :=
  if (i : ℕ) = 0 then diagMap (toLin' (blockIndexDiagonal ℂ p s))
  else if (i : ℕ) = 1 then shiftX (gradedBlocks ℂ p s h)
  else if (i : ℕ) = 2 then shiftY (gradedBlocks ℂ p s h) else 0

def nearOperator (p : ℕ) [Fact p.Prime] (s h : ℕ) {c : ℕ} (γ : Fin c → ℂ) (i : Fin c) :
    Module.End ℂ (GradedSpace p s) :=
  algebraMap ℂ _ (γ i) + baseOperator p s h i

theorem nearOperator_commutator (p : ℕ) [Fact p.Prime] (s h : ℕ) {c : ℕ} (γ : Fin c → ℂ)
    (a b : Fin c) :
    nearOperator p s h γ a * nearOperator p s h γ b -
        nearOperator p s h γ b * nearOperator p s h γ a =
      baseOperator p s h a * baseOperator p s h b -
        baseOperator p s h b * baseOperator p s h a := by
  have h1 := Algebra.commutes (R := ℂ) (γ a) (baseOperator p s h b)
  have h2 := Algebra.commutes (R := ℂ) (γ b) (baseOperator p s h a)
  have h3 := Algebra.commutes (R := ℂ) (γ a)
    (algebraMap ℂ (Module.End ℂ (GradedSpace p s)) (γ b))
  simp only [nearOperator, add_mul, mul_add]
  rw [h1, h2, h3]
  abel

theorem rk_diagMap_shiftX (h1 : 1 ≤ h) (hs : s = 2 * h) :
    rk (diagMap (toLin' (blockIndexDiagonal ℂ p s)) * shiftX (gradedBlocks ℂ p s h) -
      shiftX (gradedBlocks ℂ p s h) * diagMap (toLin' (blockIndexDiagonal ℂ p s))) =
        2 * planeDim p := by
  have hN : 11 * (s * planeDim p) = 11 * (s * planeDim p) := rfl
  have key := rank_tripleT_commutator ℂ (gradedIndex p s _ hN) h1 hs
  rw [tripleT, tripleX, ← map_mul, ← map_mul, ← map_sub, rank_gradedMatrix] at key
  rw [← key]
  congr 1
  rw [mul_add, add_mul, mul_one, one_mul]
  abel

theorem rk_baseOperator_commutator_le (h1 : 1 ≤ h) (hs : s = 2 * h) {c : ℕ} (a b : Fin c) :
    rk (baseOperator p s h a * baseOperator p s h b -
      baseOperator p s h b * baseOperator p s h a) ≤ 2 * planeDim p := by
  have hTY := diagMap_mul_shiftY (gradedBlocks ℂ p s h) (toLin' (blockIndexDiagonal ℂ p s))
    (gradedBlocks_comm ℂ 0 (by decide)) (gradedBlocks_comm ℂ 1 (by decide))
    (gradedBlocks_comm ℂ 2 (by decide)) (gradedBlocks_comm ℂ 3 (by decide))
  have hXY := shiftX_mul_shiftY (gradedBlocks ℂ p s h)
  have hTX := rk_diagMap_shiftX (p := p) h1 hs
  have hz : ∀ P Q : Module.End ℂ (GradedSpace p s), P * Q = Q * P →
      rk (P * Q - Q * P) ≤ 2 * planeDim p := by
    intro P Q hPQ
    rw [hPQ, sub_self, rk_zero]
    exact Nat.zero_le _
  unfold baseOperator
  split_ifs
  all_goals first
    | exact hz _ _ rfl
    | exact hTX.le
    | (rw [rk_sub_comm]; exact hTX.le)
    | exact hz _ _ hTY
    | exact hz _ _ hTY.symm
    | exact hz _ _ hXY
    | exact hz _ _ hXY.symm
    | exact hz _ _ (by rw [zero_mul, mul_zero])

def diagMapAlgHom (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ V →ₐ[ℂ] Module.End ℂ (Monomial → V) where
  toFun := diagMap
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' r := by ext; simp [Module.algebraMap_end_apply]

def blockValue (p : ℕ) [Fact p.Prime] (s : ℕ) {c : ℕ} (γ₀ : ℂ) (γ : Fin c → ℂ)
    (a : Fin s × Fin (planeDim p)) : Fin (c + 1) → ℂ :=
  Fin.cons ((((a.1 : ℕ) + 1 : ℕ) : ℂ) + γ₀) γ

def groundOperator (p : ℕ) [Fact p.Prime] (s : ℕ) {c : ℕ} (γ₀ : ℂ) (γ : Fin c → ℂ)
    (i : Fin (c + 1)) : Module.End ℂ (Fin s × Fin (planeDim p) → ℂ) :=
  toLin' (Matrix.diagonal fun a => blockValue p s γ₀ γ a i)

theorem lift_groundOperator {c : ℕ} (γ₀ : ℂ) (γ : Fin c → ℂ) (x : FreeAlgebra ℂ (Fin (c + 1))) :
    FreeAlgebra.lift ℂ (groundOperator p s γ₀ γ) x =
      toLin' (Matrix.diagonal fun a =>
        MvPolynomial.eval (blockValue p s γ₀ γ a) (abelianizationMap (c + 1) x)) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    ext v a
    simp [Module.algebraMap_end_apply, Matrix.mulVec_diagonal, MvPolynomial.algebraMap_eq]
  | grade1 i => simp [groundOperator, abelianizationMap]
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      Matrix.diagonal_mul_diagonal]
    simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add, Matrix.diagonal_add]
    simp

theorem diagMap_groundOperator (h : ℕ) {c : ℕ} (γ₀ : ℂ) (γ : Fin c → ℂ) (i : Fin (c + 1)) :
    nearOperator p s h (Fin.cons γ₀ γ : Fin (c + 1) → ℂ) i -
        diagMap (groundOperator p s γ₀ γ i) =
      if (i : ℕ) = 0 then 0 else baseOperator p s h i := by
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, ite_true]
    ext v t a
    simp [nearOperator, baseOperator, groundOperator, blockValue, blockIndexDiagonal,
      Matrix.mulVec_diagonal, Module.algebraMap_end_apply]; ring
  | succ j =>
    have hj : ((j.succ : Fin (c + 1)) : ℕ) ≠ 0 := by simp
    rw [ite_eq_right hj]
    ext v t a
    simp [nearOperator, groundOperator, blockValue,
      Module.algebraMap_end_apply]

theorem isUnit_lift_nearOperator (h : ℕ) {c : ℕ} (γ₀ : ℂ) (γ : Fin c → ℂ)
    (D : FreeAlgebra ℂ (Fin (c + 1)))
    (hγ : ∀ t : ℕ, MvPolynomial.eval (Fin.cons ((t : ℂ) + γ₀) γ : Fin (c + 1) → ℂ)
      (abelianizationMap (c + 1) D) ≠ 0) :
    IsUnit (FreeAlgebra.lift ℂ (nearOperator p s h (Fin.cons γ₀ γ : Fin (c + 1) → ℂ)) D) := by
  set F₀ : Fin (c + 1) → Module.End ℂ (GradedSpace p s) :=
    fun i => diagMap (groundOperator p s γ₀ γ i) with hF₀
  have hF₀f : ∀ i, IsFiltered (F₀ i) := fun i => isFiltered_diagMap _
  have hFr : ∀ i, IsRaising (nearOperator p s h (Fin.cons γ₀ γ : Fin (c + 1) → ℂ) i - F₀ i) := by
    intro i
    rw [hF₀, diagMap_groundOperator]
    split_ifs with h0
    · exact isRaising_zero
    · unfold baseOperator
      rw [ite_eq_right h0]
      split_ifs
      · exact isRaising_shiftX _
      · exact isRaising_shiftY _
      · exact isRaising_zero
  have hlift : FreeAlgebra.lift ℂ F₀ D =
      diagMap (FreeAlgebra.lift ℂ (groundOperator p s γ₀ γ) D) := by
    have e : FreeAlgebra.lift ℂ F₀ = (diagMapAlgHom _).comp
        (FreeAlgebra.lift ℂ (groundOperator p s γ₀ γ)) :=
      by
        refine FreeAlgebra.hom_ext (funext fun i => ?_)
        simp [hF₀, diagMapAlgHom]
    rw [e]
    rfl
  have hraise := (lift_filtered _ F₀ hF₀f hFr D).2.2
  rw [hlift] at hraise
  have hQ : Function.Injective (FreeAlgebra.lift ℂ (groundOperator p s γ₀ γ) D) := by
    rw [lift_groundOperator]
    intro v w hvw
    funext a
    have h1 := congrFun hvw a
    simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal] at h1
    have hne := hγ ((a.1 : ℕ) + 1)
    exact mul_left_cancel₀ (by simpa [blockValue] using hne) h1
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact injective_of_raising_perturbation _ hQ _ hraise

end

end B0174
