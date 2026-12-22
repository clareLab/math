module

public import B0028.Kronecker
public import B0028.Merge
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I : Type*} [Field K]

def tpow (S : Tensor4 I K) (m : ℕ) : Tensor4 (Fin m → I) K :=
  fun a b c d => ∏ i, S (a i) (b i) (c i) (d i)

def flattening (S : Tensor4 I K) : Matrix I (I × I × I) K :=
  Matrix.of fun i t => S i t.1 t.2.1 t.2.2

theorem curryPerm_tensorPower (S : Tensor I K) (p : ModePerm) (m : ℕ) :
    curryPerm (tensorPower S m) p = tpow (curryPerm S p) m := by
  funext a b c d
  unfold tpow curryPerm tensorPower
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  simp only [Function.comp_apply]
  generalize p j = k
  fin_cases k <;> rfl

def piProdEquiv (m : ℕ) :
    ((Fin m → I) × (Fin m → I) × (Fin m → I)) ≃ (Fin m → I × I × I) where
  toFun t i := (t.1 i, t.2.1 i, t.2.2 i)
  invFun v := (fun i => (v i).1, fun i => (v i).2.1, fun i => (v i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]

theorem rank_flattening_tpow (S : Tensor4 I K) (m : ℕ) :
    (flattening (tpow S m)).rank = (flattening S).rank^m := by
  rw [← rank_kroneckerPow]
  exact (kroneckerPow (flattening S) m).rank_submatrix (Equiv.refl _) (piProdEquiv m)

def swapHalves : ModePerm := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

omit [Field K] [Fintype I] in
theorem curryPerm_swapHalves (S : Tensor I K) (p : ModePerm) (a b c d : I) :
    curryPerm S (p.trans swapHalves) a b c d = curryPerm S p c d a b := by
  unfold curryPerm
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  generalize p i = j
  fin_cases j <;> rfl

end
end B0028
