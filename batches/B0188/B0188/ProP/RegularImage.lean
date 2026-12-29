module

public import B0183.ProP.RankMonotonicity
public import B0188.ProP.Homology

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Matrix

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] {a b c : ℕ}

theorem regularMatrix_injective :
    Function.Injective (regularMatrix (K := k) (C := C) (a := a) (b := b)) := by
  intro A B he
  refine Matrix.ext fun i j => coeff_injective ?_
  ext g
  simpa [regularMatrix] using congrFun (congrFun he (i, g)) (j, 1)

theorem regularMatrix_one [DecidableEq C] :
    regularMatrix (1 : Mat (MonoidAlgebra k C) a a) = 1 := by
  ext ⟨i, g⟩ ⟨j, h⟩
  by_cases hij : i = j <;>
    simp [regularMatrix, Matrix.one_apply, hij, one_def, Finsupp.single_apply,
      show 1 = g * h⁻¹ ↔ g = h from eq_comm.trans mul_inv_eq_one]

theorem regularMatrix_zero :
    regularMatrix (0 : Mat (MonoidAlgebra k C) a b) = 0 := by
  ext
  rfl

variable [Fintype C]

theorem exists_mul_of_regularImage_le (A : Mat (MonoidAlgebra k C) a b)
    (B : Mat (MonoidAlgebra k C) a c)
    (h : LinearMap.range (regularMatrix B).mulVecLin ≤
      LinearMap.range (regularMatrix A).mulVecLin) :
    ∃ X, A * X = B := by
  classical
  have hex (j : Fin c) : ∃ v, (regularMatrix A).mulVecLin v =
      (regularMatrix B).col (j, 1) := by
    apply h
    exact ⟨Pi.single (j, 1) 1, by simp⟩
  choose v hv using hex
  let X : Mat (MonoidAlgebra k C) b c :=
    Matrix.of fun i j => ofCoeff (Finsupp.equivFunOnFinite.symm fun g => v j (i, g))
  have he (j : Fin c) : (regularMatrix X).col (j, 1) = v j := by
    funext i
    change v j (i.1, i.2 * (1 : C)⁻¹) = _
    simp
  refine ⟨X, Matrix.ext fun i j => coeff_injective ?_⟩
  ext g
  have hx : (regularMatrix (A * X)).col (j, 1) = (regularMatrix B).col (j, 1) := by
    rw [regularMatrix_mul]
    change regularMatrix A *ᵥ (regularMatrix X).col (j, 1) = _
    rw [he]
    exact hv j
  simpa [regularMatrix] using congrFun hx (i, g)

theorem isUnit_of_regularRank (A : Mat (MonoidAlgebra k C) b b)
    (h : b * Fintype.card C ≤ (regularMatrix A).rank) : IsUnit A := by
  classical
  have ht : LinearMap.range (regularMatrix A).mulVecLin = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    exact h
  obtain ⟨X, hx⟩ := exists_mul_of_regularImage_le A (1 : Mat (MonoidAlgebra k C) b b)
    (by rw [ht]; exact le_top)
  have he : regularMatrix A * regularMatrix X = 1 := by
    rw [← regularMatrix_mul, hx, regularMatrix_one]
  refine ⟨⟨A, X, hx, regularMatrix_injective ?_⟩, rfl⟩
  rw [regularMatrix_mul, regularMatrix_one]
  exact mul_eq_one_comm.mp he

variable {p : ℕ} [Fact p.Prime] [CharP k p] {D : Type w} [Group D] [Fintype D]
  [Subsingleton D] (hC : IsPGroup p C) (f : C →* D)

include hC in
theorem map_eq_zero_of_small_rank (A : Mat (MonoidAlgebra k C) a b)
    (h : (regularMatrix A).rank < Fintype.card C) :
    A.map (mapDomainAlgHom k k f) = 0 := by
  have hr := card_mul_rank_mapDomain_le f p hC A
  have hd : Fintype.card D = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun _ => Subsingleton.elim _ _⟩
  rw [hd, mul_one] at hr
  let B := A.map (mapDomainAlgHom k k f)
  have hz : (regularMatrix B).rank = 0 := by
    by_contra hn
    exact h.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans hr)
  have he : LinearMap.range (regularMatrix B).mulVecLin = ⊥ := by
    refine (Submodule.eq_of_le_of_finrank_le bot_le ?_).symm
    exact hz.le.trans (Nat.zero_le _)
  obtain ⟨X, hx⟩ := exists_mul_of_regularImage_le (0 : Mat (MonoidAlgebra k D) a b) B
    (by rw [he]; exact bot_le)
  exact hx.symm.trans (Matrix.zero_mul _)

include hC in
theorem isUnit_of_map_rightInverse (E : Mat (MonoidAlgebra k C) b b)
    (Y : Mat (MonoidAlgebra k D) b b) (he : E.map (mapDomainAlgHom k k f) * Y = 1) :
    IsUnit E := by
  classical
  have hr := card_mul_rank_mapDomain_le f p hC E
  have ht := rank_mul_le_left (E.map (mapDomainAlgHom k k f) |> regularMatrix) (regularMatrix Y)
  rw [← regularMatrix_mul, he, regularMatrix_one, rank_one, Fintype.card_prod,
    Fintype.card_fin] at ht
  apply isUnit_of_regularRank
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := D))
  rw [mul_comm b, mul_assoc]
  exact (Nat.mul_le_mul_left _ ht).trans hr

include hC in
theorem exists_map_rightInverse_of_rank (A : Mat (MonoidAlgebra k C) a b)
    (E : Mat (MonoidAlgebra k C) b b)
    (ha : b * Fintype.card C < (regularMatrix A).rank + Fintype.card C)
    (he : (regularMatrix A).rank ≤ (regularMatrix (A * E)).rank) :
    ∃ Y, E.map (mapDomainAlgHom k k f) * Y = 1 := by
  have hr : LinearMap.range (regularMatrix (A * E)).mulVecLin =
      LinearMap.range (regularMatrix A).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ he
    rintro _ ⟨x, rfl⟩
    exact ⟨regularMatrix E *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, regularMatrix_mul]; rfl⟩
  obtain ⟨X, hx⟩ := exists_mul_of_regularImage_le (A * E) A hr.ge
  let B := 1 - E * X
  have hz : regularMatrix A * regularMatrix B = 0 := by
    rw [← regularMatrix_mul, show A * B = 0 by
      rw [show B = 1 - E * X from rfl, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, hx, sub_self],
      regularMatrix_zero]
  have hdim := homologyDimension_add_ranks _ _ hz
  rw [Fintype.card_prod, Fintype.card_fin] at hdim
  have hm := map_eq_zero_of_small_rank hC f B (by omega)
  let φ := mapDomainAlgHom k k f
  refine ⟨X.map φ, ?_⟩
  have hb : (1 - E * X).map φ = 0 := hm
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_mul, sub_eq_zero] at hb
  exact hb.symm

end B0188
