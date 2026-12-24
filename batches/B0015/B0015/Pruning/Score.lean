module

public import B0015.Search.Layout
public import B0015.Pruning.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0015.Search

open Finset

variable {d : ℕ}

def score (y : Aux d → Bool) (t : Tag d) : ℚ :=
  ∑ i, agreement (y i) (auxBits t i)

theorem score_flip (y : Aux d → Bool) (a b : Vec d) :
    score y (a,b,true) = -score y (a,b,false) := by
  have flip (i : Aux d) : auxBits (a,b,true) i = !auxBits (a,b,false) i := by
    rcases i with i | i | i | i | i | i | i <;> simp [auxBits, codeBit]
  have neg (x z : Bool) : agreement x (!z) = -agreement x z := by
    cases x <;> cases z <;> simp [agreement]
  unfold score
  simp_rw [flip, neg, sum_neg_distrib]

private theorem selector_sum (s : Cell d → Bool) (a b : Vec d) :
    (∑ ij : Cell d, agreement (s ij) (decide (a = ij.1) && decide (b = ij.2))) =
      (∑ ij, agreement (s ij) false) - 2 * agreement (s (a,b)) false := by
  have point (ij : Cell d) :
      agreement (s ij) (decide (a = ij.1) && decide (b = ij.2)) =
        agreement (s ij) false - if (a,b) = ij then 2 * agreement (s ij) false else 0 := by
    obtain ⟨i, j⟩ := ij
    by_cases ha : a = i
    · subst i
      by_cases hb : b = j
      · subst j
        cases h : s (a,b) <;> norm_num [agreement, h]
      · simp [hb]
    · simp [ha]
  simp_rw [point]
  rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]

private theorem codeVar_sum (s : Cell d → Bool) (a b : Vec d) :
    (∑ ij, agreement (s ij) (codeBit (a,b,false) ij)) =
      fullGrid (fun i j => agreement (s (i,j)) false) a b := by
  rw [Fintype.sum_prod_type, fullGrid]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [codeBit, Bool.false_xor]
  cases s (i,j) <;> cases parity i a <;> cases parity j b <;> norm_num [agreement]

private theorem large (y : Aux d → Bool) :
    ∃ a b, (2 : ℚ)^d - 3 ≤ |score y (a,b,false)| := by
  let z := ∑ i : Fin 1, agreement (y (.inl i)) false
  let uEq (a : Vec d) :=
    ∑ i : Side d, agreement (y (.inr (.inl i))) (decide (binary d a = i))
  let uLe (a : Vec d) :=
    ∑ i : Side d, agreement (y (.inr (.inr (.inl i)))) (decide (binary d a ≤ i))
  let vEq (b : Vec d) :=
    ∑ i : Side d, agreement (y (.inr (.inr (.inr (.inl i))))) (decide (binary d b = i))
  let vLe (b : Vec d) :=
    ∑ i : Side d,
      agreement (y (.inr (.inr (.inr (.inr (.inl i)))))) (decide (binary d b ≤ i))
  let g (ij : Cell d) := y (.inr (.inr (.inr (.inr (.inr (.inl ij))))))
  let w (ij : Cell d) := y (.inr (.inr (.inr (.inr (.inr (.inr ij))))))
  let r (a : Vec d) := z + uEq a + uLe a + ∑ ij, agreement (g ij) false
  let c (b : Vec d) := vEq b + vLe b
  let e (a b : Vec d) := -(2 * agreement (g (a,b)) false)
  let s (i j : Vec d) := agreement (w (i,j)) false
  have err (a b) : |e a b| ≤ 2 := by unfold e agreement; split <;> norm_num
  have unit (i j) : |s i j| = 1 := by unfold s agreement; split <;> simp
  obtain ⟨a, b, peak⟩ := walsh_peak r c e s err unit
  have parts : score y (a,b,false) = z + (uEq a + (uLe a + (vEq b + (vLe b +
      ((∑ ij : Cell d, agreement (g ij) (decide (a = ij.1) && decide (b = ij.2))) +
        ∑ ij, agreement (w ij) (codeBit (a,b,false) ij)))))) := by
    simp only [score, Aux, Fintype.sum_sum_type, auxBits, Sum.elim_inl, Sum.elim_inr,
      Bool.false_xor, z, uEq, uLe, vEq, vLe, g, w]
  refine ⟨a, b, ?_⟩
  rw [parts, selector_sum, codeVar_sum]
  unfold r c e s at peak
  convert peak using 2
  ring

theorem low (y : Aux d → Bool) : ∃ t, score y t ≤ 3 - (2 : ℚ)^d := by
  obtain ⟨a, b, peak⟩ := large y
  rcases le_abs.mp peak with pos | neg
  · exact ⟨(a,b,true), by rw [score_flip]; linarith⟩
  · exact ⟨(a,b,false), by linarith⟩

end B0015.Search
