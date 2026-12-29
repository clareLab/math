module

public import B0183.Series.Evaluation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

universe u v

variable {k : Type u} [Field k] {X : Type v}

variable (k) in
def wordPolynomial (i : ℕ) : List X → MvPolynomial (ℕ × X) k
  | [] => 1
  | x :: w => MvPolynomial.X (i, x) * wordPolynomial (i + 1) w

theorem eval_wordPolynomial [DecidableEq X] (g : ℕ × X → k) (v w : List X) (i : ℕ)
    (hl : w.length = v.length)
    (hg : ∀ n x, g (i + n, x) = if v[n]? = some x then 1 else 0) :
    MvPolynomial.eval g (wordPolynomial k i w) = if v = w then 1 else 0 := by
  induction w generalizing v i with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hl.symm
    simp [hv, wordPolynomial]
  | cons x w ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      have h := ih v (i + 1) (by simpa using hl) (fun n z => by
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using hg (n + 1) z)
      have hx := hg 0 x
      simp only [Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq] at hx
      rw [wordPolynomial, map_mul, MvPolynomial.eval_X, hx, h]
      by_cases he : y = x <;> simp [he]

def homogeneousPolynomial (J : Finset X) (f : Series k X) (i d : ℕ) :
    MvPolynomial (ℕ × X) k :=
  ∑ w ∈ words J d, MvPolynomial.C (f.coeff w) * wordPolynomial k i w

theorem homogeneousPolynomial_ne_zero {f : Series k X} {J : Finset X} {d : ℕ} {v : List X}
    (hv : v ∈ words J d) (hf : f.coeff v ≠ 0) (i : ℕ) :
    homogeneousPolynomial J f i d ≠ 0 := by
  classical
  let g : ℕ × X → k := fun p => if v[p.1 - i]? = some p.2 then 1 else 0
  have he : ∀ w ∈ words J d, MvPolynomial.eval g (wordPolynomial k i w) =
      if v = w then 1 else 0 := fun w hw => eval_wordPolynomial g v w i
        ((mem_words.mp hw).1.trans (mem_words.mp hv).1.symm) (by simp [g])
  intro h
  apply hf
  have h' := congrArg (MvPolynomial.eval g) h
  rw [homogeneousPolynomial, map_sum, map_zero, Finset.sum_eq_single_of_mem v hv] at h'
  · simpa [he v hv] using h'
  · intro w hw hn
    rw [map_mul, he w hw, ite_eq_right (Ne.symm hn), mul_zero]

end B0183.Series
