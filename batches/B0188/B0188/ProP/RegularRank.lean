module

public import B0188.ProP.RegularImage
public import B0183.ProP.MixedCharacteristicBound

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix MonoidAlgebra

universe u v

variable {k : Type u} [Field k] {C : Type v} [Group C] {a b : ℕ}

def augmentationRank (A : Mat (MonoidAlgebra k C) a b) : ℕ :=
  (regularMatrix (A.map (mapDomainAlgHom k k (1 : C →* Unit)))).rank

theorem regularMatrix_sub (A B : Mat (MonoidAlgebra k C) a b) :
    regularMatrix (A - B) = regularMatrix A - regularMatrix B := by
  ext
  rfl

variable [Fintype C]

theorem rank_complement (A : Mat (MonoidAlgebra k C) b b) (ha : A * A = A) :
    (regularMatrix A).rank + (regularMatrix (1 - A)).rank = b * Fintype.card C := by
  classical
  rw [regularMatrix_sub, regularMatrix_one]
  let L := regularMatrix A
  have he : L * L = L := by unfold L; rw [← regularMatrix_mul, ha]
  have hk : LinearMap.range (1 - L).mulVecLin = LinearMap.ker L.mulVecLin := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
        Matrix.mul_sub, Matrix.mul_one, he, sub_self, zero_mulVec]
    · intro hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx
      exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, hx, sub_zero]⟩
  have hd := L.mulVecLin.finrank_range_add_finrank_ker
  rw [← hk, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hd
  exact hd

variable {p : ℕ} [Fact p.Prime] [CharP k p] (hc : IsPGroup p C)

include hc in
theorem augmentationRank_le (A : Mat (MonoidAlgebra k C) a b) :
    augmentationRank A * Fintype.card C ≤ (regularMatrix A).rank := by
  have h := card_mul_rank_mapDomain_le (1 : C →* Unit) p hc A
  rw [Fintype.card_unit, mul_one, mul_comm] at h
  exact h

include hc in
theorem rank_of_idempotent (A : Mat (MonoidAlgebra k C) b b) (ha : A * A = A) :
    (regularMatrix A).rank = augmentationRank A * Fintype.card C := by
  let φ := mapDomainAlgHom k k (1 : C →* Unit)
  have he : A.map φ * A.map φ = A.map φ := by rw [← Matrix.map_mul, ha]
  have h : augmentationRank A + augmentationRank (1 - A) = b := by
    have hh := rank_complement (A.map φ) he
    rw [Fintype.card_unit, mul_one] at hh
    unfold augmentationRank
    rw [Matrix.map_sub _ (map_sub φ), Matrix.map_one _ (map_zero φ) (map_one φ)]
    exact hh
  have hm := congrArg (· * Fintype.card C) h
  rw [add_mul] at hm
  have := rank_complement A ha
  have := augmentationRank_le hc A
  have := augmentationRank_le hc (1 - A)
  omega

theorem rank_of_innerInverse (A : Mat (MonoidAlgebra k C) a b)
    (B : Mat (MonoidAlgebra k C) b a) (ha : A * B * A = A) :
    (regularMatrix (A * B)).rank = (regularMatrix A).rank := by
  refine le_antisymm (by rw [regularMatrix_mul]; exact rank_mul_le_left _ _) ?_
  have h := rank_mul_le_left (regularMatrix (A * B)) (regularMatrix A)
  rwa [← regularMatrix_mul, ha] at h

include hc in
theorem rank_eq_of_innerInverse (A : Mat (MonoidAlgebra k C) a b)
    (B : Mat (MonoidAlgebra k C) b a) (ha : A * B * A = A) :
    (regularMatrix A).rank = augmentationRank A * Fintype.card C := by
  let φ := mapDomainAlgHom k k (1 : C →* Unit)
  have hm : A.map φ * B.map φ * A.map φ = A.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ha]
  have he : augmentationRank (A * B) = augmentationRank A := by
    unfold augmentationRank
    rw [Matrix.map_mul]
    exact rank_of_innerInverse _ _ hm
  rw [← rank_of_innerInverse A B ha, rank_of_idempotent hc _ (by
    rw [← Matrix.mul_assoc, ha]), he]

end B0188
