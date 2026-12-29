module

public import B0189.Incidence.InfinityRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.ProjectionFamily

open Matrix SignMeasurements Resolution PlaneConfiguration
open scoped Classical ComplexOrder

def first : Scalar 2 := 1 + -1 * signValue

def second : Scalar 2 := 1 + signValue

theorem regular : Regular first second := by
  constructor
  · intro l
    fin_cases l <;> norm_num [first, signValue]
  · intro l
    fin_cases l <;> norm_num [second, signValue]
  · intro l
    fin_cases l <;> norm_num [first, second, signValue]

def resolution (i : Fin 4) := family.measurement (ray i)

theorem first_eval (i : Fin 4) :
    (resolution i).Evaluation family.input (twiceTerm (ray i)) first := by
  have g := family.sign_eval (ray i)
  exact (family.one _).add ((family.negative _).mul g
    (one_nonnegative.neg.mul g.nonnegative)) regular.left

theorem second_eval (i : Fin 4) :
    (resolution i).Evaluation family.input (plusTerm (ray i)) second :=
  (family.one _).add (family.sign_eval _) regular.right

theorem neighbour_effect (i : Fin 4) (l : Fin 2) :
    (neighbour i).effect l = (resolution i).effect l := by
  change ![rayProjection i, 1 - rayProjection i] l =
    ![family.P (ray i), 1 - family.P (ray i)] l
  rw [ray_eq]

theorem represents_neighbour (i : Fin 4) :
    (resolution i).Represents (neighbour i) (neighbour i).X (neighbour i).Y := by
  intro l r e
  change Fin 2 at r
  have he : l = r := by
    by_contra hn
    apply e
    rw [neighbour_effect]
    exact (resolution i).orthogonal l r hn
  subst r
  exact ⟨1, 1, (one_smul ℂ _).symm, (one_smul ℂ _).symm⟩

theorem complement_disjoint {i j : Fin 4} {v : MeasurementRow}
    (h : (resolution i).Pair v j.castSucc 4 first second) :
    v.Disjoint (neighbour i) := by
  apply Represents.disjoint h (represents_neighbour i)
  intro l _
  fin_cases l
  · change vector j.castSucc 4 first.1 second.1 0 ⬝ᵥ basis 4 = 0 ∧
      basis 4 ⬝ᵥ vector j.castSucc 4 first.2 second.2 0 = 0
    rw [basis_right, basis_left]
    have hj : j.castSucc ≠ 4 := (Fin.castSucc_lt_last j).ne
    simp [vector, first, second, signValue, basis, hj]
  · change vector j.castSucc 4 first.1 second.1 1 ⬝ᵥ fromColumn columns i = 0 ∧
      fromRow rows i ⬝ᵥ vector j.castSucc 4 first.2 second.2 1 = 0
    simp only [vector, first, second, signValue, Prod.fst_add, Prod.snd_add,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
      Pi.add_apply, Pi.neg_apply, Pi.one_apply, Pi.mul_apply, cons_val_one]
    have hc : fromColumn columns i 4 = 0 := by
      change fromColumn columns i (Fin.last 4) = 0
      simp only [fromColumn, extendZero, Fin.snoc_last]
    have hr : fromRow rows i 4 = 0 := by
      change fromRow rows i (Fin.last 4) = 0
      simp only [fromRow, extendZero, Fin.snoc_last]
    simp [smul_dotProduct, dotProduct_smul, basis_left, basis_right, hc, hr]

end B0189.Incidence.MeasurementRow.ProjectionFamily

end
