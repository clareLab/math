module

public import B0183.LinearAlgebra.TriangularRank
public import B0183.ProP.MixedCharacteristicBound
public import B0176.Series.Equivalences
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Series

universe u

variable {B : Type u} [CommRing B] [IsDomain B] {a c r : ℕ}

theorem innerRank_le_fractionRank [IsPrincipalIdealRing B] (A : Mat B a c) :
    innerRank A ≤ (A.map (algebraMap B (FractionRing B))).rank := by
  let ι := algebraMap B (FractionRing B)
  let C₁ := constantRingHom (B := B) (X := Empty)
  let C₂ := constantRingHom (B := FractionRing B) (X := Empty)
  have he : (A.map C₁).map (Series.map ι) = (A.map ι).map C₂ :=
    Matrix.ext fun i j => map_C ι _
  obtain ⟨P, Q, hPQ⟩ := exists_eq_mul_of_rank (A.map ι)
  have h := innerRank_map_le_of_eq_mul C₂ P Q hPQ
  rw [← he, innerRank_map_eq (K := FractionRing B),
    innerRank_map_eq_of_leftInverse C₁ constantCoeff constantCoeff_C] at h
  exact h

omit [IsDomain B] in
theorem exists_mul_eq_diagonal_of_det_ne_zero (A : Mat B a c)
    (i : Fin r → Fin a) (j : Fin r → Fin c) (h : (A.submatrix i j).det ≠ 0) :
    ∃ (s : B) (P : Mat B r a) (Q : Mat B c r), s ≠ 0 ∧
      P * A * Q = Matrix.diagonal fun _ => s := by
  let L := (1 : Mat B a a).submatrix i (Equiv.refl (Fin a))
  let M := (1 : Mat B c c).submatrix (Equiv.refl (Fin c)) j
  let T := A.submatrix i j
  have he : L * A * M = T := by
    unfold L M
    rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    rfl
  refine ⟨T.det, T.adjugate * L, M, h, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc L, he, Matrix.adjugate_mul]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

namespace Series

omit [IsDomain B] in
theorem toPowerSeries_map (K : Type*) [Field K] (ι : B →+* K) (f : Series B Unit) :
    toPowerSeries (Series.map ι f) = PowerSeries.map ι (toPowerSeries f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map]
  simp [toPowerSeries, coeff_map]

theorem exists_mul_eq_diagonal_powerSeries [IsPrincipalIdealRing B]
    (F : Mat (Series B Unit) a c) :
    ∃ (s : Series B Unit) (P : Mat (Series B Unit) (innerRank F) a)
      (Q : Mat (Series B Unit) c (innerRank F)), s ≠ 0 ∧
        P * F * Q = Matrix.diagonal fun _ => s := by
  let K := FractionRing B
  let ι := algebraMap B K
  let A := F.map (toPowerSeries (B := B))
  let A' := A.map (PowerSeries.map ι)
  have he : A' = (F.map (Series.map ι)).map (toPowerSeries (B := K)) :=
    Matrix.ext fun i j => (toPowerSeries_map K ι _).symm
  have hr : innerRank F = innerRank A' := by
    rw [he]
    exact (innerRank_map_eq (K := K) F).symm.trans
      (innerRank_map_eq_of_leftInverse (toPowerSeries (B := K)).toRingHom
        (toPowerSeries (B := K)).symm.toRingHom (fun _ => toPowerSeries.symm_apply_apply _)
        (F.map (Series.map ι))).symm
  obtain ⟨i, j, hd⟩ := exists_det_submatrix_ne_zero _
    (hr.trans_le (innerRank_le_fractionRank A'))
  have hn : (A.submatrix i j).det ≠ 0 := by
    intro hz
    apply hd
    rw [← RingHom.map_det_submatrix]
    unfold A'
    rw [← RingHom.map_det_submatrix, hz, map_zero, map_zero]
  obtain ⟨s, P, Q, hs, h⟩ := exists_mul_eq_diagonal_of_det_ne_zero A i j hn
  let e := (toPowerSeries (B := B)).symm.toRingHom
  have he' : A.map e = F := Matrix.ext fun _ _ => toPowerSeries.symm_apply_apply _
  refine ⟨e s, P.map e, Q.map e, fun h0 => hs (toPowerSeries.symm.injective
    (h0.trans (map_zero e).symm)), ?_⟩
  have hm := congrArg (fun T => Matrix.map T e) h
  rw [Matrix.map_mul, Matrix.map_mul, he'] at hm
  rw [hm]
  ext i j
  simp [Matrix.diagonal_apply, apply_ite]

end Series

end B0183
