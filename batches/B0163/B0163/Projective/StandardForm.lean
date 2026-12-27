module

public import B0163.Rank.Block
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace B0163

open Matrix Module

open scoped Kronecker

variable {k : ℕ}

abbrev BlockAlgebra (d : Fin k → ℕ) := Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ

abbrev BlockIndex (d m : Fin k → ℕ) := Σ i, Fin (d i) × Fin (m i)

variable {d : Fin k → ℕ}

def matrixUnit (i : Fin k) (p q : Fin (d i)) : BlockAlgebra d :=
  Pi.single i (Matrix.single p q 1)

theorem matrixUnit_mul_of_ne {i j : Fin k} (h : i ≠ j) (p q : Fin (d i)) (r s : Fin (d j)) :
    matrixUnit i p q * matrixUnit j r s = 0 := by
  funext l
  rw [Pi.mul_apply, Pi.zero_apply]
  by_cases hl : l = i
  · subst hl
    rw [matrixUnit, matrixUnit, Pi.single_eq_of_ne h, Matrix.mul_zero]
  · rw [matrixUnit, Pi.single_eq_of_ne hl, Matrix.zero_mul]

theorem matrixUnit_mul_self (i : Fin k) (p q r s : Fin (d i)) :
    matrixUnit i p q * matrixUnit i r s = if q = r then matrixUnit i p s else 0 := by
  funext l
  rw [Pi.mul_apply]
  by_cases hl : l = i
  · subst hl
    split_ifs with h
    · subst h
      simp [matrixUnit, Matrix.single_mul_single_same]
    · simp only [matrixUnit, Pi.single_eq_same, Pi.zero_apply]
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Matrix.single_apply]
      by_cases h1 : q = x
      · subst h1
        simp [Ne.symm h]
      · simp [h1]
  · split_ifs <;> simp [matrixUnit, Pi.single_eq_of_ne hl]

theorem sum_single_one {n : ℕ} :
    ∑ p : Fin n, Matrix.single p p (1 : ℂ) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp [Matrix.single_apply, Matrix.one_apply]
  · intro p _ hp
    simp [hp]
  · simp

theorem sum_matrixUnit : ∑ i, ∑ p, (matrixUnit i p p : BlockAlgebra d) = 1 := by
  funext l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · rw [Finset.sum_apply]
    simp only [matrixUnit, Pi.single_eq_same]
    exact sum_single_one
  · intro i _ hi
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [matrixUnit, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem mul_matrixUnit (a : BlockAlgebra d) (i : Fin k) (q r : Fin (d i)) :
    a * matrixUnit i q r = ∑ p, a i p q • matrixUnit i p r := by
  funext l
  rw [Pi.mul_apply, Finset.sum_apply]
  by_cases hl : l = i
  · subst hl
    simp only [matrixUnit, Pi.single_eq_same, Pi.smul_apply]
    ext x y
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hry : r = y <;> simp [hry]
  · simp [matrixUnit, Pi.single_eq_of_ne hl]

variable (m : Fin k → ℕ)

def standardAction (a : BlockAlgebra d) : Matrix (BlockIndex d m) (BlockIndex d m) ℂ :=
  blockDiagonal' fun i => a i ⊗ₖ (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)

theorem standardAction_mul (a b : BlockAlgebra d) :
    standardAction m (a * b) = standardAction m a * standardAction m b := by
  rw [standardAction, standardAction, standardAction, ← blockDiagonal'_mul]
  congr 1
  funext i
  rw [Pi.mul_apply, ← mul_kronecker_mul, Matrix.mul_one]

theorem standardAction_one : standardAction m (1 : BlockAlgebra d) = 1 := by
  rw [standardAction, ← blockDiagonal'_one]
  congr 1
  funext i
  simp only [Pi.one_apply, one_kronecker_one]

theorem standardAction_apply_same (a : BlockAlgebra d) (i : Fin k) (p q : Fin (d i))
    (x y : Fin (m i)) :
    standardAction m a ⟨i, (p, x)⟩ ⟨i, (q, y)⟩ =
      a i p q * (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) x y := by
  rw [standardAction, blockDiagonal'_apply_eq, kronecker_apply]

theorem standardAction_apply_ne (a : BlockAlgebra d) {i j : Fin k} (h : i ≠ j)
    (p : Fin (d i) × Fin (m i)) (q : Fin (d j) × Fin (m j)) :
    standardAction m a ⟨i, p⟩ ⟨j, q⟩ = 0 := by
  rw [standardAction, blockDiagonal'_apply_ne _ _ _ h]

theorem exists_standardForm [∀ i, NeZero (d i)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : BlockAlgebra d →ₐ[ℂ] Matrix ι ι ℂ) :
    ∃ (m : Fin k → ℕ) (P : Matrix ι (BlockIndex d m) ℂ) (P' : Matrix (BlockIndex d m) ι ℂ),
      P * P' = 1 ∧ P' * P = 1 ∧ ∀ a, φ a * P = P * standardAction m a := by
  classical
  let z : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩
  let E : ∀ i, Fin (d i) → Fin (d i) → Matrix ι ι ℂ := fun i p q => φ (matrixUnit i p q)
  have hE : ∀ i p q r s, E i p q * E i r s = if q = r then E i p s else 0 := by
    intro i p q r s
    simp only [E, ← map_mul, matrixUnit_mul_self]
    split_ifs <;> simp
  have hE' : ∀ i j, i ≠ j → ∀ p q r s, E i p q * E j r s = 0 := by
    intro i j h p q r s
    simp only [E, ← map_mul, matrixUnit_mul_of_ne h, map_zero]
  let V : ∀ i, Submodule ℂ (ι → ℂ) := fun i => LinearMap.range (E i (z i) (z i)).mulVecLin
  let m : Fin k → ℕ := fun i => finrank ℂ (V i)
  let b : ∀ i, Basis (Fin (m i)) ℂ (V i) := fun i => finBasisOfFinrankEq ℂ (V i) rfl
  let col : BlockIndex d m → ι → ℂ := fun c => E c.1 c.2.1 (z c.1) *ᵥ (b c.1 c.2.2 : ι → ℂ)
  let P : Matrix ι (BlockIndex d m) ℂ := Matrix.of fun r c => col c r
  have hPv : ∀ v, P *ᵥ v = ∑ c, v c • col c := by
    intro v
    funext r
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hfix : ∀ i x, E i (z i) (z i) *ᵥ (b i x : ι → ℂ) = b i x := by
    intro i x
    obtain ⟨w, hw⟩ := (b i x).2
    rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hE, ite_eq_left rfl]
  have hproj : ∀ (j : Fin k) (q : Fin (d j)) (v : BlockIndex d m → ℂ),
      E j (z j) q *ᵥ (P *ᵥ v) = ∑ x, v ⟨j, (q, x)⟩ • (b j x : ι → ℂ) := by
    intro j q v
    rw [hPv, Matrix.mulVec_sum, Fintype.sum_sigma, Finset.sum_eq_single j]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE, ite_eq_left rfl, hfix]
      · intro p _ hp
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE, ite_eq_right (Ne.symm hp),
          Matrix.zero_mulVec, smul_zero]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE' j i (Ne.symm hi), Matrix.zero_mulVec,
        smul_zero]
    · simp
  have hinj : Function.Injective P.mulVec := by
    intro v w hvw
    have h0 : P *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    funext ⟨j, (q, x)⟩
    have h1 := hproj j q (v - w)
    rw [h0, Matrix.mulVec_zero] at h1
    have h2 : (∑ x, (v - w) ⟨j, (q, x)⟩ • b j x : V j) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul]
      exact h1.symm
    have h3 := Fintype.linearIndependent_iff.1 (b j).linearIndependent _ h2 x
    rw [Pi.sub_apply, sub_eq_zero] at h3
    exact h3
  have hsurj : Function.Surjective P.mulVec := by
    intro w
    have hw : w = ∑ i, ∑ p, E i p (z i) *ᵥ (E i (z i) p *ᵥ w) := by
      have h1 : w = φ 1 *ᵥ w := by rw [map_one, Matrix.one_mulVec]
      conv_lhs => rw [h1, ← sum_matrixUnit, map_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mulVec_mulVec]
      change E i p p *ᵥ w = _
      rw [hE, ite_eq_left rfl]
    have hmem : ∀ i p, E i (z i) p *ᵥ w ∈ V i := fun i p =>
      ⟨E i (z i) p *ᵥ w, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hE, ite_eq_left rfl]⟩
    let coef : BlockIndex d m → ℂ := fun c =>
      (b c.1).repr ⟨E c.1 (z c.1) c.2.1 *ᵥ w, hmem c.1 c.2.1⟩ c.2.2
    refine ⟨coef, ?_⟩
    rw [hPv, Fintype.sum_sigma]
    conv_rhs => rw [hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 := congrArg Subtype.val ((b i).sum_repr ⟨E i (z i) p *ᵥ w, hmem i p⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    rw [← h2, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_smul]
  let e := LinearEquiv.ofBijective (Matrix.toLin' P) ⟨hinj, hsurj⟩
  refine ⟨m, P, LinearMap.toMatrix' (e.symm : (ι → ℂ) →ₗ[ℂ] (BlockIndex d m → ℂ)), ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_toLin' P, ← LinearMap.toMatrix'_comp]
    have : (Matrix.toLin' P).comp (e.symm : (ι → ℂ) →ₗ[ℂ] (BlockIndex d m → ℂ)) =
        LinearMap.id := by
      exact LinearMap.ext fun v => e.apply_symm_apply v
    rw [this, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_toLin' P, ← LinearMap.toMatrix'_comp]
    have : (e.symm : (ι → ℂ) →ₗ[ℂ] (BlockIndex d m → ℂ)).comp (Matrix.toLin' P) =
        LinearMap.id := by
      exact LinearMap.ext fun v => e.symm_apply_apply v
    rw [this, LinearMap.toMatrix'_id]
  · intro a
    ext r c
    obtain ⟨i, p, x⟩ := c
    have hL : (φ a * P) r ⟨i, (p, x)⟩ = (φ a *ᵥ col ⟨i, (p, x)⟩) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply]
    have hcol : φ a *ᵥ col ⟨i, (p, x)⟩ = ∑ p', a i p' p • col ⟨i, (p', x)⟩ := by
      change φ a *ᵥ (E i p (z i) *ᵥ (b i x : ι → ℂ)) = _
      rw [Matrix.mulVec_mulVec]
      change (φ a * φ (matrixUnit i p (z i))) *ᵥ _ = _
      rw [← map_mul, mul_matrixUnit, map_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [map_smul, Matrix.smul_mulVec]
    rw [hL, hcol, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · rw [Finset.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [standardAction_apply_same, Matrix.one_apply_eq, mul_one, Pi.smul_apply, smul_eq_mul,
          mul_comm]
        rfl
      · intro x' _ hx'
        rw [standardAction_apply_same, Matrix.one_apply_ne hx', mul_zero, mul_zero]
      · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun c _ => by rw [standardAction_apply_ne m a hj, mul_zero]
    · simp

end B0163
