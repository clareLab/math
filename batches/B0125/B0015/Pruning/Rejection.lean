module

public import B0015.Search.Frozen
public import B0015.Pruning.Encoding
public import B0015.Pruning.Exactness
public import B0015.Pruning.Score
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0015.Search

open B0015.Statements Finset

variable {n d : ℕ}

def lowTag (y : Aux d → Bool) : Tag d :=
  ((each (tagIndex d)).find? fun t => decide (score y t ≤ 3 - (2:ℚ)^d)).getD
    ((fun _ => false), (fun _ => false), false)

theorem lowTag_bound (y : Aux d → Bool) :
    score y (lowTag y) ≤ 3 - (2:ℚ)^d := by
  let ok (t : Tag d) := decide (score y t ≤ 3 - (2:ℚ)^d)
  unfold lowTag
  cases h : (each (tagIndex d)).find? ok with
  | none =>
    obtain ⟨t, ht⟩ := low y
    have no := List.find?_eq_none.mp h t (mem_each ..)
    exact (no (decide_eq_true ht)).elim
  | some t =>
    have take : ok t = true := List.find?_some h
    exact of_decide_eq_true take

def readVars (z : Assignment) : Var n d → Bool := restrict (numbering n d) z

def readAux (n d : ℕ) (z : Assignment) : Aux d → Bool := fun i => readVars (n := n) z (.inr i)

theorem signed_distance (x : Vec n) (t : Tag d) (z y : Assignment)
    (code : readVars y = encode x t) :
    (size n d : ℚ) - 2 * (((range (size n d)).filter fun i => z i ≠ y i).card : ℚ) =
      (∑ i : Fin n, agreement (readVars (d := d) z (src i)) (x i)) + score (readAux n d z) t := by
  have term (a b : Bool) : agreement a b = 1 - 2 * (if a ≠ b then 1 else 0 : ℚ) := by
    cases a <;> cases b <;> norm_num [agreement]
  calc
    _ = ∑ i : Var n d, agreement (readVars z i) (readVars y i) := by
      simp only [term, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
        nsmul_eq_mul, mul_one, var_card, readVars, number_hamming]
    _ = _ := by rw [code, Fintype.sum_sum_type]; rfl

theorem excluded {r : ℕ} (room : 2*r + n + 3 < size n d + 2^d)
    (x : Vec n) (z y : Assignment) (t : Tag d) (code : readVars y = encode x t)
    (near : ((range (size n d)).filter fun i => z i ≠ y i).card ≤ r) :
    t ≠ lowTag (readAux n d z) := by
  intro eq
  have small : (∑ i : Fin n, agreement (readVars (d := d) z (src i)) (x i)) ≤ (n : ℚ) := by
    refine (sum_le_sum (g := fun _ => (1:ℚ)) fun _ _ => ?_).trans_eq (by simp)
    unfold agreement
    split <;> norm_num
  have loss : (((range (size n d)).filter fun i => z i ≠ y i).card : ℚ) ≤ r :=
    Nat.cast_le.mpr near
  have gap : 2 * (r:ℚ) + n + 3 < size n d + (2:ℚ)^d := by exact_mod_cast room
  have same := signed_distance x t z y code
  rw [eq] at same
  linarith [lowTag_bound (readAux n d z)]

def WithinRadius (guess : CNF → Assignment) (N r : ℕ) : Prop :=
  ∀ f : CNF, Exact f → (f.flatten.map Prod.fst).toFinset = range N →
    Satisfiable f → ∃ y, eval f y = true ∧ ((range N).filter fun i => guess f i ≠ y i).card ≤ r

def queryCNF (F : Formula (Fin n)) (T : Table n d) (k : ℕ) : CNF :=
  number (numbering n d) (compile F T k)

def prune (F : Formula (Fin n)) (guess : CNF → Assignment) (T : Table n d) (k : ℕ) :
    Tag d := lowTag (readAux n d (guess (queryCNF F T k)))

theorem halfRadiusAt_withinRadius {guess : CNF → Assignment} (ok : HalfRadiusAt guess) (N : ℕ) :
    WithinRadius guess N (N / 2) := ok N

variable {F : Formula (Fin n)} {guess : CNF → Assignment} {r b : ℕ}

theorem frozen_keeps (valid : Exact F) (small : n ≤ b)
    (ok : FrozenWithinRadius guess (size n d) b r) (room : 2*r + n + 3 < size n d + 2^d) :
    KeepsLive F (prune (d := d) F guess) := by
  apply keeps_iff.mpr
  intro T k t live only
  let q := queryCNF F T k
  have sat : Satisfiable q := by
    obtain ⟨x, good, pre⟩ := live
    exact (number_sat_iff ..).mpr ⟨encode x t, (compile_iff ..).mpr ⟨t, x, good, pre, rfl⟩⟩
  have fixed : FrozenOutside q (size n d) b := by
    apply frozenOutside_number _ _ small (auxBits t)
    intro y yes j
    obtain ⟨a, x, good, pre, rfl⟩ := (compile_iff ..).mp yes
    rw [only a ⟨x,good,pre⟩]
    rfl
  obtain ⟨y, yes, close⟩ := ok q (number_exact _ (compile_exact F T k valid))
    (number_scope _ _ (compile_occurs F T k)) sat fixed
  unfold q queryCNF at yes
  rw [eval_number] at yes
  obtain ⟨a, x, good, pre, code⟩ := (compile_iff ..).mp yes
  exact (only a ⟨x,good,pre⟩) ▸ excluded room x (guess q) y a code close

theorem prune_keeps (valid : Exact F) (ok : WithinRadius guess (size n d) r)
    (room : 2*r + n + 3 < size n d + 2^d) : KeepsLive F (prune (d := d) F guess) :=
  frozen_keeps valid (le_refl n) (fun f shape scope sat _ => ok f shape scope sat) room

end B0015.Search
