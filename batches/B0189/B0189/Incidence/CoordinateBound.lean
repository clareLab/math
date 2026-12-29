module

public import B0189.Incidence.CoordinateGram

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Matrix

variable {R : Type} [Ring R] [Algebra ℂ R] {K M X : R}

def signedSum (x : Fin 3 → R) (i : Fin 4) := ∑ j, tetrahedronMatrix ℂ i j • x j

theorem signedSum_mul (x y : Fin 3 → R) (h : ∀ i j, x i * y j = if i = j then M else 0)
    (i j : Fin 4) :
    signedSum x i * signedSum y j =
      (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j • M := by
  rw [signedSum, signedSum, Finset.sum_mul, Matrix.mul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · rw [smul_mul_assoc, mul_smul_comm, h, ite_eq_left rfl, smul_smul, transpose_apply]
  · intro l _ hl
    rw [smul_mul_assoc, mul_smul_comm, h, ite_eq_right (Ne.symm hl), smul_zero, smul_zero]
  · simp

theorem FourCoordinates.rank_bound (f : FourCoordinates R K) (d : IdempotentDimension R)
    (left : ∀ a b, d.dim (a * b) ≤ d.dim a) (right : ∀ a b, d.dim (a * b) ≤ d.dim b)
    (hd : d.dim 1 = 5 * d.dim K)
    (x y : Fin 3 → R) (hxy : ∀ i j, x i * y j = if i = j then M else 0)
    (P Z : Fin 4 → R) (hp : ∀ i, IsCoordinate K (P i)) (hi : ∀ i, P i * P i = P i)
    (hs : ∀ i, P i + P i + P i = signedSum y i * signedSum x i)
    (hz : ∀ i, IsPoint d K (Z i))
    (k : Fin 4 → Fin 4) (hk : ∀ i, i ≠ k i)
    (A B : R) (ha : IsCoordinate K A) (hb : IsCoordinate K B)
    (hab : A + B = (-16 : ℂ) • K) (hba : B * A = (32 : ℂ) • K)
    (hc : ∀ i j, f.y j * Z i =
      f.y (k i) * Z i + if i = j then A * (f.y (k i) * Z i) else 0)
    (hr : ∀ i j, Z i * f.x j =
      Z i * f.x (k i) + if i = j then Z i * f.x (k i) * B else 0)
    (ht : ∀ i, (P i * f.y (k i) + (K - P i) * f.p) * Z i = 0)
    (ht' : ∀ i, Z i * (f.x (k i) * P i + f.e * (K - P i)) = 0)
    (hx : X * X = X) (he : X * f.e = 0) (hq : f.p * X = 0)
    (hxl : ∀ i, X * Z i = 0) (hxr : ∀ i, Z i * X = 0) :
    d.dim X ≤ d.dim M := by
  have he' : f.e * f.p * f.e = f.e := by rw [mul_assoc, f.pe, f.ek]
  have hP (i) : P i = (3 : ℂ)⁻¹ • (signedSum y i * signedSum x i) := by
    have H : (3 : ℂ) • P i = signedSum y i * signedSum x i := by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul, hs]
    rw [← H, inv_smul_smul₀ (by norm_num : (3 : ℂ) ≠ 0)]
  refine tetrahedron_rank_bound d left right (f.column A) (f.row B)
    (signedSum x) (signedSum y) (f.column_right ha) (f.gram ha hb hab hba)
    (E := f.e * f.p) (by rw [← mul_assoc, he']) ?_ ?_ ?_ hx ?_ (signedSum_mul x y hxy) ?_ ?_
  · intro i
    rw [mul_assoc, f.column_zero, mul_zero]
  · intro i
    rw [← mul_assoc, f.row_zero, zero_mul]
  · rw [hd, d.cyclic he', f.pe]
    ring
  · rw [← mul_assoc, he, zero_mul]
  · intro i
    have hu := support_column f.kk (hp i) (hi i) (hz i) (f.column A i) f.e (f.y (k i)) f.p
      (by rw [f.column_entry A ha, ite_eq_right (hk i), add_zero]) (f.ye _) (f.column_zero _ _)
      f.pe (f.ky _) f.kp (f.column_right ha _) (f.column_form A _ i (k i) (hc i))
      (ht i) (hxl i) he
    rw [hP, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc] at hu
    exact ⟨_, hu⟩
  · intro i
    have hv := support_row f.kk (hp i) (hi i) (hz i) (f.row B i) f.p (f.x (k i)) f.e
      (by rw [f.row_entry B hb, ite_eq_right (hk i), add_zero]) (f.px _) (f.row_zero _ _)
      f.pe (f.xk _) f.ek (f.row_left hb _) (f.row_form B _ i (k i) (hr i))
      (ht' i) (hxr i) hq
    rw [hP, smul_mul_assoc, mul_assoc (signedSum y i), ← mul_smul_comm] at hv
    exact ⟨_, hv⟩

end B0189.Incidence

end
