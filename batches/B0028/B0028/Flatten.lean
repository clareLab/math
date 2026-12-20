module

public import B0028.Kronecker
public import B0028.Merge
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I : Type*} [Field K]

def repeatQ (S : Quad I K) (m : ℕ) : Quad (Fin m → I) K :=
  fun a b c d => ∏ i, S (a i) (b i) (c i) (d i)

def flat (S : Quad I K) : Matrix I (I × I × I) K :=
  Matrix.of fun i t => S i t.1 t.2.1 t.2.2

theorem read_power (S : Tensor I K) (p : Frame) (m : ℕ) :
    read (tensorPower S m) p = repeatQ (read S p) m := by
  funext a b c d
  unfold repeatQ read tensorPower
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  simp only [Function.comp_apply]
  generalize p j = k
  fin_cases k <;> rfl

def collect (m : ℕ) :
    ((Fin m → I) × (Fin m → I) × (Fin m → I)) ≃ (Fin m → I × I × I) where
  toFun t i := (t.1 i, t.2.1 i, t.2.2 i)
  invFun v := (fun i => (v i).1, fun i => (v i).2.1, fun i => (v i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]

theorem rank_repeat (S : Quad I K) (m : ℕ) :
    (flat (repeatQ S m)).rank = (flat S).rank^m := by
  rw [← parallel_rank]
  exact (parallel (flat S) m).rank_submatrix (Equiv.refl _) (collect m)

def complement : Frame := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

omit [Field K] [Fintype I] in
theorem exchange (S : Tensor I K) (p : Frame) (a b c d : I) :
    read S (p.trans complement) a b c d = read S p c d a b := by
  unfold read
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  generalize p i = j
  fin_cases j <;> rfl

end
end B0028
