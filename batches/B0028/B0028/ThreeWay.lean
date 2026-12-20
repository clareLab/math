module

public import B0028.Span
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0028
open Finset Submodule Module
noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I]

def probe [DecidableEq I] (i j : I) : K := if j = i then 1 else 0

omit [FiniteDimensional K V] in
theorem single [DecidableEq I] (i : I) (f : I → V) :
    mix (probe (K := K) i) f = f i := by
  simp [mix, probe, ite_smul]

theorem two_axes (F : I → I → V) (b c : ℕ)
    (col : ∀ w : I → K, dim K (fun j => mix w (F j)) ≤ b)
    (row : ∀ j, dim K (F j) ≤ c) :
    dim K (fun p : I × I => F p.1 p.2) ≤ (2*b)*c := by
  let P := fun i => spanOf K (F i)
  refine flatten_bound (K := K) F (fun p : I × I => F p.1 p.2)
    (fun p => ⟨p.1, p.2, rfl⟩) c (2*b) row ?_
  intro s live
  obtain ⟨w, t, sub, large, seen⟩ := half_avoid s F (others P s) live
  have bound := independent P s t sub (fun i => mix w (F i))
    (fun _ => mix_mem _ _) seen
  exact large.trans (Nat.mul_le_mul_left 2 (bound.trans (col w)))

def view (F : I → I → I → V) (u v : I → K) (i : I) : V :=
  mix u (fun j => mix v (F i j))

def turn (F : I → I → I → V) (j i k : I) := F i j k
def last (F : I → I → I → V) (k i j : I) := F i j k

set_option maxHeartbeats 600000 in
theorem product [Nonempty I] (F : I → I → I → V) (a b c : ℕ)
    (one : ∀ u v : I → K, dim K (view F u v) ≤ a)
    (two : ∀ u v : I → K, dim K (view (turn F) u v) ≤ b)
    (three : ∀ u v : I → K, dim K (view (last F) u v) ≤ c) :
    dim K (fun p : I × I × I => F p.1 p.2.1 p.2.2) ≤ 8*(a*b*c) := by
  classical
  let G := fun (i : I) (p : I × I) => F i p.1 p.2
  let P := fun i => spanOf K (G i)
  have cap (i : I) : dim K (G i) ≤ (2*b)*c := by
    refine two_axes (F i) b c (fun w => ?_) (fun j => ?_)
    · have eq : view (turn F) (probe (K := K) i) w = fun j => mix w (F i j) := by
        funext j
        rw [view, single]
        rfl
      rw [← eq]
      exact two _ _
    have eq : view (last F) (probe (K := K) i) (probe j) = F i j := by
      funext k
      rw [view, single, single]
      rfl
    rw [← eq]
    exact three _ _
  rw [show 8*(a*b*c) = (4*a)*((2*b)*c) by ring]
  refine flatten_bound (K := K) G (fun p : I × I × I => G p.1 p.2)
    (fun p => ⟨p.1, p.2, rfl⟩) ((2*b)*c) (4*a) cap ?_
  intro s live
  choose! witness found using live
  let f (i k : I) := F i (witness i).1 k
  obtain ⟨v, t, st, first, seen⟩ := half_avoid s f (others P s)
    (fun i hi => ⟨(witness i).2, found i hi⟩)
  let g (i j : I) := mix v (F i j)
  obtain ⟨u, r, tr, second, kept⟩ := half_avoid t g (others P s)
    (fun i hi => ⟨(witness i).1, seen i hi⟩)
  have own (i : I) : view F u v i ∈ P i := by
    unfold view mix
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (mem_spanOf (K := K) (G i) (j, k)))))
  have size := (independent P s r (tr.trans st) (view F u v) own kept).trans (one u v)
  omega

end
end B0028
