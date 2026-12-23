module

public import B0059.Basic.ColumnMonomial

@[expose] public section

namespace B0059

open Matrix

noncomputable section

def piKronecker {S Q : Type} (k : ℕ) (M : Fin k → Matrix (S × Q) (S × Q) ℂ) :
    Matrix ((Fin k → S) × (Fin k → Q)) ((Fin k → S) × (Fin k → Q)) ℂ :=
  fun p q => ∏ c, M c (p.1 c, p.2 c) (q.1 c, q.2 c)

theorem sum_pairs_prod {S Q : Type} [Fintype S] [Fintype Q] (k : ℕ) (f : Fin k → S × Q → ℂ) :
    ∑ r : (Fin k → S) × (Fin k → Q), ∏ c, f c (r.1 c, r.2 c) = ∏ c, ∑ y, f c y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => S) (fun _ => Q)).symm
    _ _ (fun _ => rfl)

theorem piKronecker_mul {S Q : Type} [Fintype S] [Fintype Q] (k : ℕ)
    (M N : Fin k → Matrix (S × Q) (S × Q) ℂ) :
    piKronecker k M * piKronecker k N = piKronecker k (fun c => M c * N c) := by
  ext p q
  simp only [piKronecker, Matrix.mul_apply]
  rw [← sum_pairs_prod]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]

theorem piKronecker_conjTranspose {S Q : Type} (k : ℕ) (M : Fin k → Matrix (S × Q) (S × Q) ℂ) :
    (piKronecker k M)ᴴ = piKronecker k (fun c => (M c)ᴴ) := by
  ext p q
  simp only [piKronecker, conjTranspose_apply, star_prod]

theorem piKronecker_one {S Q : Type} [DecidableEq S] [DecidableEq Q] (k : ℕ) :
    piKronecker k (fun _ => (1 : Matrix (S × Q) (S × Q) ℂ)) = 1 := by
  ext p q
  simp only [piKronecker, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : p = q
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right]
    intro hc
    apply h
    exact Prod.ext (funext fun c => (Prod.ext_iff.mp (hc c)).1)
      (funext fun c => (Prod.ext_iff.mp (hc c)).2)

theorem piKronecker_complete {S Q O : Type} [Fintype S] [Fintype Q] [DecidableEq S] [DecidableEq Q]
    [Fintype O] (k : ℕ) (M : Fin k → O → Matrix (S × Q) (S × Q) ℂ)
    (hM : ∀ c, ∑ o, (M c o)ᴴ * M c o = 1) :
    ∑ o : Fin k → O, (piKronecker k fun c => M c (o c))ᴴ * piKronecker k (fun c => M c (o c)) =
      1 := by
  calc ∑ o : Fin k → O, (piKronecker k fun c => M c (o c))ᴴ * piKronecker k (fun c => M c (o c))
      = ∑ o : Fin k → O, piKronecker k (fun c => (M c (o c))ᴴ * M c (o c)) := by
        simp only [piKronecker_conjTranspose, piKronecker_mul]
    _ = piKronecker k (fun c => ∑ o, (M c o)ᴴ * M c o) := by
        ext p q
        rw [Matrix.sum_apply]
        simp only [piKronecker, Matrix.sum_apply]
        rw [Fintype.prod_sum]
    _ = 1 := by simp only [hM, piKronecker_one]

theorem piKronecker_apply {S Q : Type} (k : ℕ) (M : Fin k → Matrix (S × Q) (S × Q) ℂ)
    (p q : (Fin k → S) × (Fin k → Q)) :
    piKronecker k M p q = ∏ c, M c (p.1 c, p.2 c) (q.1 c, q.2 c) := rfl

end

end B0059
