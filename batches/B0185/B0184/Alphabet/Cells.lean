module

public import B0184.Alphabet.Entropy

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {R : Type} [Fintype R]

abbrev Space (R : Type) := Bool × Bool × R

def weights (a b c : R → ℝ) (z : Space R) : ℝ :=
  if z.1 then (if z.2.1 then 0 else c z.2.2)
  else if z.2.1 then b z.2.2 else a z.2.2

def X (z : Space R) := z.1

def Y (z : Space R) := z.2.1

variable (a b c : R → ℝ) {S : Type} [Fintype S]

omit [Fintype S] in

theorem law_weights (f : Space R → S) (s : S) :
    law (weights a b c) f s = law a (fun i => f (false, false, i)) s +
      law b (fun i => f (false, true, i)) s + law c (fun i => f (true, false, i)) s := by
  simp [law_def, sum_filter, Fintype.sum_prod_type, weights]
  ring

theorem law_xy :
    law (weights a b c) (fun z => (X z, Y z)) =
      fun z => if z.1 then (if z.2 then 0 else ∑ i, c i)
      else if z.2 then ∑ i, b i else ∑ i, a i := by
  funext z
  rw [law_weights]
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [X, Y, law_def]

theorem entropy_record (F : R → S) :
    entropy (weights a b c) (fun z => F z.2.2) =
      H (law a F) + H (law b F) + H (law c F) -
        tripleOverlap (law a F) (law b F) (law c F) := by
  rw [H_law]
  simp only [H, law_weights, tripleOverlap, jointLoss, sum_add_distrib, sum_sub_distrib]
  ring

theorem entropy_x (F : R → S) :
    entropy (weights a b c) (fun z => (X z, F z.2.2)) =
      H (law a F) + H (law b F) + H (law c F) - overlap (law a F) (law b F) := by
  have e : ∀ i, law (weights a b c) (fun z => (X z, F z.2.2)) (true, i) = law c F i := by
    intro i
    rw [law_weights]
    simp [X, law_def]
  have e' : ∀ i, law (weights a b c) (fun z => (X z, F z.2.2)) (false, i) =
      law a F i + law b F i := by
    intro i
    rw [law_weights]
    simp [X, law_def]
  rw [H_law]
  simp only [H, Fintype.sum_prod_type, Fintype.sum_bool, e, e', overlap, loss,
    sum_add_distrib, sum_sub_distrib]
  ring

theorem entropy_y (F : R → S) :
    entropy (weights a b c) (fun z => (Y z, F z.2.2)) =
      H (law a F) + H (law b F) + H (law c F) - overlap (law a F) (law c F) := by
  have e : ∀ i, law (weights a b c) (fun z => (Y z, F z.2.2)) (true, i) = law b F i := by
    intro i
    rw [law_weights]
    simp [Y, law_def]
  have e' : ∀ i, law (weights a b c) (fun z => (Y z, F z.2.2)) (false, i) =
      law a F i + law c F i := by
    intro i
    rw [law_weights]
    simp [Y, law_def]
  rw [H_law]
  simp only [H, Fintype.sum_prod_type, Fintype.sum_bool, e, e', overlap, loss,
    sum_add_distrib, sum_sub_distrib]
  ring

theorem entropy_xy (F : R → S) :
    entropy (weights a b c) (fun z => (X z, Y z, F z.2.2)) =
      H (law a F) + H (law b F) + H (law c F) := by
  have e : ∀ x y i, law (weights a b c) (fun z => (X z, Y z, F z.2.2)) (x, y, i) =
      weights (law a F) (law b F) (law c F) (x, y, i) := by
    intro x y i
    rw [law_weights]
    cases x <;> cases y <;> simp [X, Y, law_def, weights]
  rw [H_law]
  simp only [H, Fintype.sum_prod_type, Fintype.sum_bool, e]
  simp [weights]
  ring

theorem mutualInfo_xy :
    mutualInfo (weights a b c) X Y =
      negMulLog (∑ i, a i) + negMulLog (∑ i, b i) + negMulLog (∑ i, c i) -
      loss (∑ i, a i) (∑ i, b i) - loss (∑ i, a i) (∑ i, c i) := by
  simp only [mutualInfo, H_law, law_xy, H, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [law_weights]
  simp [law_def, X, Y, loss]
  ring

theorem deficit_three (F G : R → S) :
    mutualInfo (weights a b c) X Y -
      costTOf (weights a b c) X Y (fun z => F z.2.2) (fun z => G z.2.2) =
    overlap (law a F) (law b F) + overlap (law a F) (law c F) +
    overlap (law a G) (law b G) + overlap (law a G) (law c G) -
    loss (∑ i, a i) (∑ i, b i) - loss (∑ i, a i) (∑ i, c i) -
    tripleOverlap (law a (fun i => (F i, G i))) (law b (fun i => (F i, G i)))
      (law c (fun i => (F i, G i))) -
    (H (law a F) + H (law a G) - H (law a (fun i => (F i, G i))) - negMulLog (∑ i, a i)) -
    (H (law b F) + H (law b G) - H (law b (fun i => (F i, G i))) - negMulLog (∑ i, b i)) -
    (H (law c F) + H (law c G) - H (law c (fun i => (F i, G i))) - negMulLog (∑ i, c i)) := by
  rw [mutualInfo_xy, costTOf, condMutualInfo, condMutualInfo, mutualInfo,
    entropy_x a b c F, entropy_y a b c F, entropy_xy a b c F,
    entropy_x a b c G, entropy_y a b c G, entropy_xy a b c G,
    entropy_record a b c (fun i => (F i, G i))]
  ring

end Alphabet

end B0184
