module

public import B0198.Moment.Cube.LevelValues

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem sum_zmod_two_eq {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

theorem refinement_add_right {V : Type} [AddCommGroup V] (q : Refinement V) (x y z : V) :
    q.B x (y + z) = q.B x y + q.B x z := by
  rw [q.symm, q.add, q.symm y, q.symm z]

theorem top_expand {V : Type} [AddCommGroup V] (q : Refinement V)
    (a₀₀ a₁₀ a₀₁ a₁₁ b₀₀ b₁₀ b₀₁ b₁₁ : V) :
    top q (a₀₀ + a₁₀ + a₀₁ + a₁₁, a₁₀ + a₁₁, a₀₁ + a₁₁, a₁₁)
        (b₀₀ + b₁₀ + b₀₁ + b₁₁, b₁₀ + b₁₁, b₀₁ + b₁₁, b₁₁) =
      q.B a₀₀ b₁₁ + q.B a₁₀ b₀₁ + q.B a₀₁ b₁₀ + q.B a₁₁ b₀₀ := by
  unfold top pair
  simp only [q.add, refinement_add_right]
  rw [q.symm b₁₁ a₀₀, q.symm b₁₁ a₁₀, q.symm b₁₁ a₀₁, q.symm b₁₁ a₁₁, q.symm b₀₁ a₁₀,
    q.symm b₀₁ a₁₁]
  have h4 : (4 : R) = 0 := by decide
  linear_combination (-q.B a₁₁ b₁₁) * h4

theorem sum_betaFour_eq_top {n : ℕ} (hn : 2 ≤ n) (q : Refinement (Local.LevelModule D T k))
    (hq : ∀ s t, q.B s t = Local.levelPairing D T s t) (U U' : Local.GroupRing D T k n) :
    ∑ e, Local.betaFour D T (residueMap D T n 2 (U e))
        (residueMap D T n 2 (U' (e + topVector k))) =
      top q (Local.components U) (Local.components U') := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hc : ∀ V : Local.GroupRing D T k n, Local.components V =
      ((fun e => residueMap D T n 2 (V (e, 0, 0))) + (fun e => residueMap D T n 2 (V (e, 1, 0))) +
        (fun e => residueMap D T n 2 (V (e, 0, 1))) + (fun e => residueMap D T n 2 (V (e, 1, 1))),
        (fun e => residueMap D T n 2 (V (e, 1, 0))) + (fun e => residueMap D T n 2 (V (e, 1, 1))),
        (fun e => residueMap D T n 2 (V (e, 0, 1))) + (fun e => residueMap D T n 2 (V (e, 1, 1))),
        fun e => residueMap D T n 2 (V (e, 1, 1))) := by
    intro V
    unfold Local.components
    simp only [residueMap_add hn]
    rfl
  have hL : ∑ e, Local.betaFour D T (residueMap D T n 2 (U e))
      (residueMap D T n 2 (U' (e + topVector k))) =
      (∑ e, Local.betaFour D T (residueMap D T n 2 (U (e, 0, 0)))
        (residueMap D T n 2 (U' (e + 1, 1, 1))) +
      ∑ e, Local.betaFour D T (residueMap D T n 2 (U (e, 1, 0)))
        (residueMap D T n 2 (U' (e + 1, 0, 1)))) +
      ∑ e, Local.betaFour D T (residueMap D T n 2 (U (e, 0, 1)))
        (residueMap D T n 2 (U' (e + 1, 1, 0))) +
      ∑ e, Local.betaFour D T (residueMap D T n 2 (U (e, 1, 1)))
        (residueMap D T n 2 (U' (e + 1, 0, 0))) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    simp only [Fintype.sum_prod_type, sum_zmod_two_eq, topVector, Prod.mk_add_mk, zero_add, h11,
      ← Pi.one_def]
    abel
  rw [hL, hc U, hc U', top_expand]
  simp only [hq, Local.levelPairing]

end B0198.Moment.Cube
