module

public import B0028.Span
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0028
open Finset Submodule Module
noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I]

def unitVec [DecidableEq I] (i j : I) : K := if j = i then 1 else 0

omit [FiniteDimensional K V] in
theorem linComb_unitVec [DecidableEq I] (i : I) (f : I → V) :
    linComb (unitVec (K := K) i) f = f i := by
  simp [linComb, unitVec, ite_smul]

theorem dim_pairs_le (F : I → I → V) (b c : ℕ)
    (col : ∀ w : I → K, dim K (fun j => linComb w (F j)) ≤ b)
    (row : ∀ j, dim K (F j) ≤ c) :
    dim K (fun p : I × I => F p.1 p.2) ≤ (2*b)*c := by
  let P := fun i => spanOf K (F i)
  refine flatten_bound (K := K) F (fun p : I × I => F p.1 p.2)
    (fun p => ⟨p.1, p.2, rfl⟩) c (2*b) row ?_
  intro s hnot
  obtain ⟨w, t, sub, large, hnot'⟩ := exists_linComb_notMem_half s F (others P s) hnot
  have bound := independent P s t sub (fun i => linComb w (F i))
    (fun _ => linComb_mem _ _) hnot'
  exact large.trans (Nat.mul_le_mul_left 2 (bound.trans (col w)))

def contract2 (F : I → I → I → V) (u v : I → K) (i : I) : V :=
  linComb u (fun j => linComb v (F i j))

def swap01 (F : I → I → I → V) (j i k : I) := F i j k
def rotate (F : I → I → I → V) (k i j : I) := F i j k

set_option maxHeartbeats 600000 in
theorem dim_triples_le [Nonempty I] (F : I → I → I → V) (a b c : ℕ)
    (one : ∀ u v : I → K, dim K (contract2 F u v) ≤ a)
    (two : ∀ u v : I → K, dim K (contract2 (swap01 F) u v) ≤ b)
    (three : ∀ u v : I → K, dim K (contract2 (rotate F) u v) ≤ c) :
    dim K (fun p : I × I × I => F p.1 p.2.1 p.2.2) ≤ 8*(a*b*c) := by
  classical
  let G := fun (i : I) (p : I × I) => F i p.1 p.2
  let P := fun i => spanOf K (G i)
  have hrank (i : I) : dim K (G i) ≤ (2*b)*c := by
    refine dim_pairs_le (F i) b c (fun w => ?_) (fun j => ?_)
    · have eq : contract2 (swap01 F) (unitVec (K := K) i) w = fun j => linComb w (F i j) := by
        funext j
        rw [contract2, linComb_unitVec]
        rfl
      rw [← eq]
      exact two _ _
    have eq : contract2 (rotate F) (unitVec (K := K) i) (unitVec j) = F i j := by
      funext k
      rw [contract2, linComb_unitVec, linComb_unitVec]
      rfl
    rw [← eq]
    exact three _ _
  rw [show 8*(a*b*c) = (4*a)*((2*b)*c) by ring]
  refine flatten_bound (K := K) G (fun p : I × I × I => G p.1 p.2)
    (fun p => ⟨p.1, p.2, rfl⟩) ((2*b)*c) (4*a) hrank ?_
  intro s hnot
  choose! witness found using hnot
  let f (i k : I) := F i (witness i).1 k
  obtain ⟨v, t, st, first, hnot'⟩ := exists_linComb_notMem_half s f (others P s)
    (fun i hi => ⟨(witness i).2, found i hi⟩)
  let g (i j : I) := linComb v (F i j)
  obtain ⟨u, r, tr, second, hnot''⟩ := exists_linComb_notMem_half t g (others P s)
    (fun i hi => ⟨(witness i).1, hnot' i hi⟩)
  have hmem (i : I) : contract2 F u v i ∈ P i := by
    unfold contract2 linComb
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (mem_spanOf (K := K) (G i) (j, k)))))
  have size := (independent P s r (tr.trans st) (contract2 F u v) hmem hnot'').trans (one u v)
  omega

end
end B0028
