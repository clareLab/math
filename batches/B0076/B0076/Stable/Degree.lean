module

public import B0076.Stable.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

namespace B0076

open Polynomial Matrix

variable {σ : Type}

noncomputable def coeffInX (k : ℕ) (Q : MvPolynomial σ ℂ[X]) : MvPolynomial σ ℂ :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d ((Q.coeff d).coeff k)

theorem coeff_coeffInX (k : ℕ) (Q : MvPolynomial σ ℂ[X]) (d : σ →₀ ℕ) :
    (coeffInX k Q).coeff d = (Q.coeff d).coeff k := by
  classical
  rw [coeffInX, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Polynomial.coeff_zero]

theorem coeffInX_add (k : ℕ) (P Q : MvPolynomial σ ℂ[X]) :
    coeffInX k (P + Q) = coeffInX k P + coeffInX k Q := by
  ext d
  simp [coeff_coeffInX]

theorem coeffInX_sub (k : ℕ) (P Q : MvPolynomial σ ℂ[X]) :
    coeffInX k (P - Q) = coeffInX k P - coeffInX k Q := by
  ext d
  simp [coeff_coeffInX]

theorem coeffInX_zero (k : ℕ) : coeffInX k (0 : MvPolynomial σ ℂ[X]) = 0 := by
  ext d
  simp [coeff_coeffInX]

theorem coeffInX_C (k : ℕ) (a : ℂ[X]) :
    coeffInX k (MvPolynomial.C a : MvPolynomial σ ℂ[X]) = MvPolynomial.C (a.coeff k) := by
  classical
  ext d
  rw [coeff_coeffInX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

theorem coeffInX_mul_X [DecidableEq σ] (k : ℕ) (p : MvPolynomial σ ℂ[X]) (j : σ) :
    coeffInX k (p * MvPolynomial.X j) = coeffInX k p * MvPolynomial.X j := by
  ext d
  rw [coeff_coeffInX, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs
  · rw [coeff_coeffInX]
  · simp

theorem coeffInX_pderiv [DecidableEq σ] (k : ℕ) (i : σ) (Q : MvPolynomial σ ℂ[X]) :
    coeffInX k (MvPolynomial.pderiv i Q) = MvPolynomial.pderiv i (coeffInX k Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.pderiv_C, coeffInX_zero, coeffInX_C, MvPolynomial.pderiv_C]
  | add p q hp hq => rw [map_add, coeffInX_add, coeffInX_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [MvPolynomial.pderiv_mul, coeffInX_add, coeffInX_mul_X, hp, coeffInX_mul_X,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Ne.symm hij, coeffInX_zero]

theorem coeff_specializeVars (k : ℕ) (Q : MvPolynomial σ ℂ[X]) (z : σ → ℂ) :
    (specializeVars Q fun i => z i).coeff k = MvPolynomial.eval z (coeffInX k Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => rw [specializeVars, MvPolynomial.eval₂Hom_C, coeffInX_C, MvPolynomial.eval_C]; rfl
  | add p q hp hq => rw [specializeVars, map_add, coeff_add, ← specializeVars, ← specializeVars, hp,
      hq, coeffInX_add, map_add]
  | mul_X p j hp =>
    rw [specializeVars, map_mul, MvPolynomial.eval₂Hom_X', ← specializeVars, coeff_mul_C, hp,
      coeffInX_mul_X, map_mul, MvPolynomial.eval_X]

def IsMonicInX (Q : MvPolynomial σ ℂ[X]) (n : ℕ) : Prop :=
  ∀ k, n ≤ k → coeffInX k Q = MvPolynomial.C (if k = n then 1 else 0)

theorem IsMonicInX.sub_pderiv [DecidableEq σ] {Q : MvPolynomial σ ℂ[X]} {n : ℕ}
    (hQ : IsMonicInX Q n) (i : σ) : IsMonicInX (Q - MvPolynomial.pderiv i Q) n := fun k hk => by
  rw [coeffInX_sub, coeffInX_pderiv, hQ k hk, MvPolynomial.pderiv_C, sub_zero]

theorem IsMonicInX.prodOneSubPderiv [DecidableEq σ] {Q : MvPolynomial σ ℂ[X]} {n : ℕ}
    (hQ : IsMonicInX Q n) (L : List σ) : IsMonicInX (prodOneSubPderiv L Q) n := by
  induction L with
  | nil => exact hQ
  | cons i L ih =>
    rw [prodOneSubPderiv_cons]
    exact ih.sub_pderiv i

theorem IsMonicInX.monic {Q : MvPolynomial σ ℂ[X]} {n : ℕ} (hQ : IsMonicInX Q n) (z : σ → ℂ) :
    (specializeVars Q z).Monic ∧ (specializeVars Q z).natDegree = n := by
  have hle : (specializeVars Q z).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_specializeVars, hQ N hN.le]
    simp [hN.ne']
  have hn : (specializeVars Q z).coeff n = 1 := by
    rw [coeff_specializeVars, hQ n le_rfl]
    simp
  have heq : (specializeVars Q z).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hn]; exact one_ne_zero))
  refine ⟨?_, heq⟩
  rw [Monic, leadingCoeff, heq, hn]

theorem IsMonicInX.coeff_pderiv [DecidableEq σ] {Q : MvPolynomial σ ℂ[X]} {n : ℕ}
    (hQ : IsMonicInX Q n) (i : σ) (z : σ → ℂ) (k : ℕ) (hk : n ≤ k) :
    (specializeVars (MvPolynomial.pderiv i Q) z).coeff k = 0 := by
  rw [coeff_specializeVars, coeffInX_pderiv, hQ k hk, MvPolynomial.pderiv_C, map_zero]

variable {n : Type} [Fintype n] [DecidableEq n] [Fintype σ]

theorem specializeVars_detPoly (H : Matrix n n ℂ) (B : σ → Matrix n n ℂ) (z : σ → ℂ) :
    specializeVars (detPoly H B) z = (H - ∑ i, z i • B i).charpoly := by
  rw [specializeVars, detPoly, RingHom.map_det, charpoly]
  congr 1
  ext a b
  rw [charmatrix_apply]
  by_cases hab : a = b
  · subst hab
    simp [RingHom.mapMatrix_apply, Matrix.sum_apply]
    ring
  · simp [RingHom.mapMatrix_apply, Matrix.sum_apply, hab]
    ring

theorem isMonicInX_detPoly (H : Matrix n n ℂ) (B : σ → Matrix n n ℂ) :
    IsMonicInX (detPoly H B) (Fintype.card n) := by
  intro k hk
  refine MvPolynomial.funext fun z => ?_
  rw [← coeff_specializeVars, MvPolynomial.eval_C, specializeVars_detPoly]
  split_ifs with h
  · subst h
    have := (H - ∑ i, z i • B i).charpoly_monic
    rw [Monic, leadingCoeff, charpoly_natDegree_eq_dim] at this
    exact this
  · exact coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; omega)

end B0076
