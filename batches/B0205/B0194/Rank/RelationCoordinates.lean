module

public import B0194.Rank.RelationComposition

@[expose] public noncomputable section

namespace B0194.PP

open Matrix Hom
open scoped Classical

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  (ρ : SylvesterRank R)

theorem ofMatrix_sum {ι : Type} (s : Finset ι) (A : ι → Matrix μ κ R) :
    ofMatrix ρ (∑ i ∈ s, A i) = ∑ i ∈ s, ofMatrix ρ (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [ofMatrix_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ofMatrix_add, ih]

variable {ρ}

theorem sum_compose {ι : Type} (s : Finset ι) (g : ι → Hom ρ μ ν) (f : Hom ρ κ μ) :
    (∑ i ∈ s, g i).compose f = ∑ i ∈ s, (g i).compose f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_compose, ih]

theorem compose_sum {ι : Type} (s : Finset ι) (g : Hom ρ μ ν) (f : ι → Hom ρ κ μ) :
    g.compose (∑ i ∈ s, f i) = ∑ i ∈ s, g.compose (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, compose_add, ih]

variable (ρ)

abbrev End (ρ : SylvesterRank R) := Hom ρ Unit Unit

def inclusion (j : κ) : Hom ρ Unit κ :=
  ofMatrix ρ (Matrix.of fun i _ => if i = j then 1 else 0)

def projection (j : κ) : Hom ρ κ Unit :=
  ofMatrix ρ (Matrix.of fun _ i => if i = j then 1 else 0)

def scalar : R →+* End ρ where
  toFun a := ofMatrix ρ (Matrix.of fun _ _ => a)
  map_zero' := rfl
  map_one' := by
    change ofMatrix ρ _ = identity ρ Unit
    rw [← ofMatrix_one]
    congr 1
  map_add' a b := ofMatrix_add ρ (Matrix.of fun _ _ => a) (Matrix.of fun _ _ => b)
  map_mul' a b := by
    change ofMatrix ρ _ = compose (ofMatrix ρ _) (ofMatrix ρ _)
    rw [← ofMatrix_mul]
    congr 1
    ext
    simp [Matrix.mul_apply]

theorem sum_inclusion_projection :
    (∑ i : κ, (inclusion ρ i).compose (projection ρ i)) = identity ρ κ := by
  simp only [inclusion, projection, ← ofMatrix_mul, ← ofMatrix_sum]
  rw [← ofMatrix_one]
  congr 1
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem projection_inclusion (i j : κ) :
    (projection ρ i).compose (inclusion ρ j) = if i = j then identity ρ Unit else 0 := by
  rw [projection, inclusion, ← ofMatrix_mul, ← ofMatrix_one, ← ofMatrix_zero]
  split <;> congr 1 <;> ext a b <;>
    simp_all [Matrix.mul_apply, eq_comm]

variable {ρ}

def entries (f : Hom ρ κ μ) : Matrix μ κ (End ρ) :=
  Matrix.of fun i j => (projection ρ i).compose (f.compose (inclusion ρ j))

theorem entries_ofMatrix (ρ : SylvesterRank R) (A : Matrix μ κ R) :
    entries (ofMatrix ρ A) = A.map (scalar ρ) := by
  ext i j
  change compose (projection ρ i) (compose (ofMatrix ρ A) (inclusion ρ j)) =
    ofMatrix ρ (Matrix.of fun (_ _ : Unit) => A i j)
  rw [projection, inclusion, ← ofMatrix_mul, ← ofMatrix_mul]
  congr 1
  ext
  simp [Matrix.mul_apply, ite_mul, mul_ite]

theorem entries_compose (g : Hom ρ μ ν) (f : Hom ρ κ μ) :
    entries (g.compose f) = entries g * entries f := by
  ext i j
  change (projection ρ i).compose ((g.compose f).compose (inclusion ρ j)) = _
  calc
    _ = (projection ρ i).compose
        ((g.compose (∑ k : μ, (inclusion ρ k).compose (projection ρ k))).compose
          (f.compose (inclusion ρ j))) := by
      rw [sum_inclusion_projection, compose_identity, compose_assoc]
    _ = _ := by
      rw [compose_sum, sum_compose, compose_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ = compose ((projection ρ i).compose (g.compose (inclusion ρ k)))
        ((projection ρ k).compose (f.compose (inclusion ρ j)))
      simp only [compose_assoc]

theorem entries_add (g f : Hom ρ κ μ) : entries (g + f) = entries g + entries f := by
  ext i j
  simp [entries, add_compose, compose_add]

theorem entries_zero : entries (0 : Hom ρ κ μ) = 0 := by
  ext i j
  simp [entries]

theorem entries_identity [DecidableEq κ] : entries (identity ρ κ) = 1 := by
  rw [← ofMatrix_one, entries_ofMatrix, Matrix.map_one _ (map_zero _) (map_one _)]

end B0194.PP
