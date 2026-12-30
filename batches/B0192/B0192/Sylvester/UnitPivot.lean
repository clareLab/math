module

public import B0192.Sylvester.Pivot

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem card_delete (a : ι) : Fintype.card {i // i ≠ a} + 1 = Fintype.card ι := by
  have he := Fintype.card_congr (Equiv.sumCompl (fun i : ι => i = a))
  rw [Fintype.card_sum, add_comm] at he
  have hh : Fintype.card {i // i = a} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun i => Subtype.ext i.2⟩
  rw [hh] at he
  exact he

def deletionMatrix (R : Type*) [Ring R] (a : ι) : Matrix ι {i // i ≠ a} R :=
  (1 : Matrix ι ι R).submatrix id Subtype.val

def eliminationMatrix (v : Matrix ι Unit R) (a : ι) (c : R) : Matrix {i // i ≠ a} ι R :=
  Matrix.of fun i j => (if i.val = j then 1 else 0) - v i () * (if a = j then c else 0)

theorem mul_deletionMatrix (A : Matrix κ ι R) (a : ι) :
    A * deletionMatrix R a = A.submatrix id Subtype.val := by
  ext i j
  simp [deletionMatrix, Matrix.mul_apply, Matrix.one_apply, mul_ite]

theorem elimination_identities (v : Matrix ι Unit R) (a : ι) (c : R)
    (hc : c * v a () = 1) (hc' : v a () * c = 1) :
    ∃ d : Matrix Unit ι R,
      deletionMatrix R a * eliminationMatrix v a c + v * d = 1 ∧
      eliminationMatrix v a c * deletionMatrix R a = 1 ∧
      eliminationMatrix v a c * v = 0 ∧ d * v = 1 := by
  let d : Matrix Unit ι R := Matrix.of fun _ j => if a = j then c else 0
  have hd : d * v = 1 := by
    ext i j
    cases i
    cases j
    simp [d, Matrix.mul_apply, ite_mul, hc]
  refine ⟨d, ?_, ?_, ?_, hd⟩
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases h : i = a
    · subst i
      have hz (k : {i // i ≠ a}) : deletionMatrix R a a k = 0 := by
        simp [deletionMatrix, Ne.symm k.2]
      simp only [hz, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases hj : a = j
      · subst j
        simp [Matrix.mul_apply, d, hc']
      · simp [Matrix.mul_apply, d, hj]
    · rw [Finset.sum_eq_single_of_mem (⟨i, h⟩ : {i // i ≠ a}) (Finset.mem_univ _)]
      · simp [deletionMatrix, eliminationMatrix, Matrix.one_apply, Matrix.mul_apply, d]
      intro k _ hk
      have hne : i ≠ k.val := fun e => hk (Subtype.ext e.symm)
      simp [deletionMatrix, hne]
  · rw [mul_deletionMatrix]
    ext i j
    simp [eliminationMatrix, Matrix.one_apply, Ne.symm j.2, Subtype.ext_iff]
  · have he : eliminationMatrix v a c = (1 - v * d).submatrix Subtype.val id := by
      ext i j
      simp [eliminationMatrix, Matrix.mul_apply, Matrix.one_apply, d]
    rw [he]
    have hz : (1 - v * d) * v = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hd, Matrix.one_mul, Matrix.mul_one, sub_self]
    ext i j
    exact congrArg (fun M => M i.val j) hz

variable [Fintype κ]

theorem satisfiesNullity_of_unit_column [DecidableEq κ] (A : Matrix ι κ R) (b : κ → R) (j : κ)
    (hj : IsUnit (b j))
    (h : SatisfiesNullity (fromCols (A.submatrix id (Subtype.val : {k // k ≠ j} → κ))
      (Matrix.of fun i (_ : Unit) => ∑ k, A i k * b k))) : SatisfiesNullity A := by
  let v : Matrix κ Unit R := Matrix.of fun k _ => b k
  obtain ⟨u, hu⟩ := hj
  obtain ⟨d, hd, -⟩ := elimination_identities v j (↑u⁻¹ : R)
    (by change _ * b j = _; rw [← hu, Units.inv_mul])
    (by change b j * _ = _; rw [← hu, Units.mul_inv])
  apply satisfiesNullity_of_column_complement A _ _ _ _ hd (card_delete j)
  rw [mul_deletionMatrix]
  exact h

theorem satisfiesNullity_of_unit_pivot (M : Matrix ι κ R) (v : Matrix ι Unit R)
    (a : ι) (c : R) (hc : c * v a () = 1) (hc' : v a () * c = 1)
    (h : SatisfiesNullity (eliminationMatrix v a c * M)) : SatisfiesNullity (fromCols M v) := by
  obtain ⟨d, he, hy, hv, hd⟩ := elimination_identities v a c hc hc'
  exact satisfiesNullity_of_pivot M v _ _ d he hy hv hd (card_delete a) h

end B0192
