module

public import B0176.Series.FieldKernel

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {K : Type u} [Field K] {X : Type w} {a b : ℕ}

theorem diagonal_blocks_le_width (A : Mat (Series K X) a b) (d : ℕ) {r : ℕ}
    (P : Fin d → Mat (Series K X) a r) (Q : Fin d → Mat (Series K X) r b)
    (hdiag : ∀ i, P i * Q i = A) (hoff : ∀ i j, i ≠ j → P i * Q j = 0) :
    d * innerRank A ≤ r := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    obtain ⟨l, k, U, W, Y, hlk, -, hgen, -, hP⟩ := exists_kernel_complement (P 0)
    have hfirst : innerRank A ≤ k := by
      refine innerRank_le_of_eq_mul (P 0 * W) (Y * Q 0) ?_
      rw [← Matrix.mul_assoc, ← hP, hdiag]
    have hcol : ∀ (i : Fin d) (t : Fin b), ∃ f,
        (fun j => Q i.succ j t) = U *ᵥ f := by
      intro i t
      apply hgen
      have hz := hoff 0 i.succ (Fin.succ_ne_zero _).symm
      exact funext fun p => congrFun (congrFun hz p) t
    choose f hf using hcol
    let D : Fin d → Mat (Series K X) l b := fun i => Matrix.of fun j t => f i t j
    have hD : ∀ i : Fin d, U * D i = Q i.succ :=
      fun i => Matrix.ext fun j t => (congrFun (hf i t) j).symm
    have hrest := ih (fun i => P i.succ * U) D
      (fun i => by rw [Matrix.mul_assoc, hD, hdiag])
      (fun i j hij => by
        rw [Matrix.mul_assoc, hD]
        exact hoff _ _ (fun h => hij (Fin.succ_inj.mp h)))
    rw [Nat.succ_mul]
    omega

end B0176.Series
