module

public import B0013.WideSharp
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

def side (h M : Nat) := Nat.findGreatest (fun j => j^degree h < M) M + 1

theorem side_pos (h M : Nat) : 0 < side h M := Nat.succ_pos _

theorem capacity (h M : Nat) : M ≤ side h M ^ degree h := by
  by_contra! less
  have sm := (Nat.le_self_pow (by simp [degree]) (side h M)).trans less.le
  have huge := Nat.le_findGreatest (P := fun j => j^degree h < M) sm less
  exact Nat.not_succ_le_self _ huge

theorem padding {M : Nat} (h : Nat) (pos : 0 < M) :
    side h M ^ degree h ≤ 2^degree h * M := by
  let l := Nat.findGreatest (fun j => j^degree h < M) M
  have prev : l^degree h < M := Nat.findGreatest_spec (P := fun j => j^degree h < M)
    (Nat.zero_le M) (by simpa [degree] using pos)
  by_cases zero : l = 0
  · change (l+1)^degree h ≤ _
    rw [zero, zero_add, one_pow]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have le : side h M ≤ 2*l := by change l+1 ≤ 2*l; omega
  exact (Nat.pow_le_pow_left le _).trans ((mul_pow ..).trans_le (Nat.mul_le_mul_left _ prev.le))

variable {n M : Nat} [NeZero M]

def index (h M : Nat) [NeZero M] (z : TermIndex h (side h M)) : Fin M :=
  ⟨(addr h _ z).val % M, Nat.mod_lt _ (NeZero.pos _)⟩

theorem onto (h M : Nat) [NeZero M] : Function.Surjective (index h M) := by
  intro i
  refine ⟨(addr h _).symm ⟨i.val, i.isLt.trans_le (capacity h M)⟩, ?_⟩
  exact Fin.ext (by simp [index, Nat.mod_eq_of_lt i.isLt])

def negate (h : Nat) (f : Three n M) : ThreeDNF h (side h M) n := fun z l =>
  let t := f (index h M z) l
  (t.1, !t.2)

theorem negation (h : Nat) (f : Three n M) :
    (∀ y, DNF (negate h f) y) ↔ ¬ HasSolution f := by
  classical
  unfold HasSolution
  push Not
  apply forall_congr'
  intro y
  constructor
  · rintro ⟨z, no⟩
    refine ⟨index h M z, fun l => ?_⟩
    have e := no l
    simp [negate] at e
    simp [e]
  rintro ⟨i, no⟩
  obtain ⟨z, rfl⟩ := onto h M i
  refine ⟨z, fun l => ?_⟩
  simp only [negate]
  exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ (no l)

end B0013.Wide
