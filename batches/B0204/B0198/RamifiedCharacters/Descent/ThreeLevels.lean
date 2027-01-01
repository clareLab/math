module

public import B0198.RamifiedCharacters.Defs
import B0198.Sums.Defs
import B0198.Sums.Rectangle
import B0198.Sums.Cubes
import B0198.Sums.Truncation
import B0198.Sums.Transfer
import Mathlib.Tactic.Positivity

public section

namespace B0198.RamifiedCharacters

open Filter Topology Finset B0198.Sums
open scoped BigOperators

theorem three_level_descent : Statements.ThreeLevelDescent := by
  intro Ω I _ P G s z C r b h N M h₈ hu hs hz he hc
  have hn (X : ℕ) : 0 ≤ N X := Nat.cast_nonneg _
  have hp (X : ℕ) : 0 ≤ mass P X :=
    expect_nonneg fun _ _ => B0198.Sums.indicator_nonneg _
  have step (R : ℕ) (hR : R ≥ 1) (j : ℕ) (hj : j ≥ 8) :
      upperBound (fun X => M R (j + 3) X - M R j X / 2) 0 :=
    phase_recurrence (s R j) (s R (j + 3)) (z R j) N hn (hs R hR j hj)
      (hz R hR j hj) (he R hR j hj) (hc R hR j hj)
  have hd := (B0198.Sums.successive_truncation (mass P) M C hp h₈ step hu).2.2
  refine ⟨hd, ?_⟩
  intro hb hex hm hgood T ht
  have hall := B0198.Sums.restricted_moments Ω P G r b h hd hb hex hm hgood
  let f := fun X x => (1 + (r X x : ℝ)) ^ h * B0198.Sums.indicator (P X x)
  have hf (X : ℕ) (x : Ω X) : 0 ≤ f X x :=
    mul_nonneg (by positivity) (B0198.Sums.indicator_nonneg _)
  exact B0198.Sums.subfamily Ω T f hf ht hall

end B0198.RamifiedCharacters
