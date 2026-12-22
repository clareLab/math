module

public import B0040.Basic.Commutator
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {D K : Type*} [Fintype D] [DecidableEq D] [Ring K]

def xm (i j : D) (u : K) : Matrix D D K := 1 + Matrix.single i j u

theorem single_mul_single_self {i j : D} (h : i ≠ j) (u v : K) :
    Matrix.single i j u * Matrix.single i j v = 0 :=
  Matrix.single_mul_single_of_ne u i j i (Ne.symm h) v

theorem xm_mul_xm {i j : D} (h : i ≠ j) (u v : K) : xm i j u * xm i j v = xm i j (u + v) := by
  simp only [xm, add_mul, mul_add, one_mul, mul_one, single_mul_single_self h, add_zero,
    Matrix.single_add]
  abel

omit [Fintype D] in
theorem xm_zero (i j : D) : xm i j (0 : K) = 1 := by
  simp [xm]

def xg (i j : D) (u : K) : GL D K :=
  if h : i = j then 1 else
    ⟨xm i j u, xm i j (-u), by rw [xm_mul_xm h, add_neg_cancel, xm_zero],
      by rw [xm_mul_xm h, neg_add_cancel, xm_zero]⟩

theorem coe_xg {i j : D} (h : i ≠ j) (u : K) : (xg i j u : Matrix D D K) = xm i j u := by
  simp [xg, h]

theorem xg_mul {i j : D} (h : i ≠ j) (u v : K) : xg i j u * xg i j v = xg i j (u + v) := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_xg h, coe_xg h, coe_xg h, xm_mul_xm h]

theorem xg_zero (i j : D) : xg i j (0 : K) = 1 := by
  by_cases h : i = j
  · simp [xg, h]
  · refine Units.ext ?_
    rw [coe_xg h, xm_zero, Units.val_one]

theorem xg_inv {i j : D} (h : i ≠ j) (u : K) : (xg i j u)⁻¹ = xg i j (-u) := by
  rw [inv_eq_iff_mul_eq_one, xg_mul h, add_neg_cancel, xg_zero]

theorem xg_pow {i j : D} (h : i ≠ j) (u : K) (n : ℕ) : xg i j u ^ n = xg i j (n • u) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, xg_zero]
  | succ n ih => rw [pow_succ, ih, xg_mul h, succ_nsmul]

theorem xm_commute {i j k l : D} (hjk : j ≠ k) (hli : l ≠ i) (u v : K) :
    xm i j u * xm k l v = xm k l v * xm i j u := by
  simp only [xm, add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne u i j k hjk v, Matrix.single_mul_single_of_ne v k l i hli u]
  abel

theorem xg_commute {i j k l : D} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i)
    (u v : K) : Commute (xg i j u) (xg k l v) := by
  show xg i j u * xg k l v = xg k l v * xg i j u
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_xg hij, coe_xg hkl]
  exact xm_commute hjk hli u v

theorem one_add_commutator {R : Type*} [Ring R] {a b : R} (haa : a * a = 0) (hbb : b * b = 0)
    (hba : b * a = 0) : (1 + a) * (1 + b) * (1 + -a) * (1 + -b) = 1 + a * b := by
  have haba : a * b * a = 0 := by rw [mul_assoc, hba, mul_zero]
  have habb : a * b * b = 0 := by rw [mul_assoc, hbb, mul_zero]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, haa, hbb, hba, haba, habb,
    add_zero]
  abel

theorem xg_comm {i j k : D} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : K) :
    ⁅xg i j u, xg j k v⁆ = xg i k (u * v) := by
  refine Units.ext ?_
  rw [commutatorElement_def, xg_inv hij, xg_inv hjk]
  simp only [Units.val_mul, coe_xg hij, coe_xg hjk, coe_xg hik, xm, ← Matrix.single_neg]
  rw [one_add_commutator (single_mul_single_self hij u u) (single_mul_single_self hjk v v)
    (Matrix.single_mul_single_of_ne v j k i (Ne.symm hik) u), Matrix.single_mul_single_same]

theorem rnest_path : ∀ {r : ℕ} (κ : Fin (r + 2) → D), Function.Injective κ →
    ∀ u : Fin (r + 1) → K,
      rnest (List.ofFn fun t : Fin (r + 1) => xg (κ t.castSucc) (κ t.succ) (u t)) =
        xg (κ 0) (κ (Fin.last (r + 1))) (List.ofFn u).prod
  | 0, κ, _, u => by
    show rnest [xg (κ 0) (κ 1) (u 0)] = xg (κ 0) (κ 1) [u 0].prod
    simp
  | r + 1, κ, hκ, u => by
    have ih := rnest_path (fun t : Fin (r + 2) => κ t.succ) (hκ.comp (Fin.succ_injective _))
      (fun t => u t.succ)
    simp only [Fin.succ_castSucc] at ih
    rw [List.ofFn_succ, rnest_cons (by simp), ih, xg_comm]
    · simp only [Fin.castSucc_zero, Fin.succ_last, List.ofFn_succ, List.prod_cons]
    · exact hκ.ne (by simp)
    · exact hκ.ne (by simp [Fin.ext_iff])
    · exact hκ.ne (by simp [Fin.ext_iff])

end B0040
