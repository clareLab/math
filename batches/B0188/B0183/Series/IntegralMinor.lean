module

public import B0183.Series.IntegralRepresentation
public import B0183.ProP.MixedCharacteristicBound

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open Matrix

universe u v w

variable {K : Type v} [Field K] {X : Type w} {m n q : ℕ}

def repeatMatrix (n : ℕ) : Mat K m m →+* Matrix (Fin n × Fin m) (Fin n × Fin m) K where
  toFun A := Matrix.of fun i j => if i.1 = j.1 then A i.2 j.2 else 0
  map_zero' := by ext; simp
  map_one' := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.one_apply, Prod.ext_iff, ite_and]
  map_add' A B := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_mul' A B := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : i.1 = j.1 <;> simp [h]

variable {R : Type u} [CommRing R] [Algebra R K]

theorem rank_matrixEvaluation_eq (F : Mat (Series R X) n n)
    (φ : Series R X →+* Mat K m m) (ρ : Series R X →+* Mat R m m)
    (U : Mat K m m) (hU : IsUnit U)
    (he : ∀ f, φ f * U = U * (ρ f).map (algebraMap R K)) :
    (matrixEvaluation φ F).rank = ((matrixEvaluation ρ F).map (algebraMap R K)).rank := by
  let T := repeatMatrix n U
  have ht : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp (hU.map (repeatMatrix n))
  have hm : matrixEvaluation φ F * T = T * (matrixEvaluation ρ F).map (algebraMap R K) := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun (he (F i.1 j.1)) i.2) j.2
    simp only [Matrix.mul_apply, Matrix.map_apply] at h
    simpa [T, repeatMatrix, matrixEvaluation, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, Finset.sum_ite_irrel] using h
  rw [← rank_mul_eq_left_of_isUnit_det T _ ht, hm, rank_mul_eq_right_of_isUnit_det T _ ht]

variable [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Finite X]

theorem exists_integral_minor (F : Mat (Series R X) n n)
    (ψ : Series K X →+* Mat K m m) (hψ : ∀ s, ψ (C s) = s • 1)
    (l : ℕ) (hl : ∀ f : Series K X, (∀ w : List X, w.length < l → f.coeff w = 0) → ψ f = 0)
    (i j : Fin q → Fin n × Fin m)
    (hd : ((matrixEvaluation ψ (F.map (mapRingHom (algebraMap R K)))).submatrix i j).det ≠ 0) :
    ∃ (ρ : Series R X →+* Mat R m m) (i' j' : Fin q → Fin n × Fin m),
      (∀ s, ρ (C s) = s • 1) ∧ (∀ f, (∀ w : List X, w.length < l → f.coeff w = 0) → ρ f = 0) ∧
        ((matrixEvaluation ρ F).submatrix i' j').det ≠ 0 := by
  let ι := algebraMap R K
  let φ := ψ.comp (mapRingHom (X := X) ι)
  have he : ∀ s, φ (C s) = ι s • 1 := fun s => by
    rw [RingHom.comp_apply, mapRingHom_apply, map_C, hψ]
  have hφ : ∀ f : Series R X, (∀ w : List X, w.length < l → f.coeff w = 0) → φ f = 0 := by
    intro f hf
    refine hl _ fun w hw => ?_
    rw [mapRingHom_apply, coeff_map, hf w hw, map_zero]
  obtain ⟨ρ, U, hu, hρ, hρ', he'⟩ := exists_integral_representation φ he l hφ
  have hr := (matrixEvaluation φ F).rank_submatrix_le i j
  change ((matrixEvaluation φ F).submatrix i j).det ≠ 0 at hd
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin,
    rank_matrixEvaluation_eq F φ ρ U hu he'] at hr
  obtain ⟨i', j', h⟩ := exists_det_submatrix_ne_zero _ hr
  refine ⟨ρ, i', j', hρ, hρ', fun hz => h ?_⟩
  rw [← RingHom.map_det_submatrix, hz, map_zero]

end B0183.Series
