module

public import B0163.Rank.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MatrixAlgebra

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem exists_rank_factor [DecidableEq n] (A : Matrix m n k) :
    ∃ (P : Matrix m (Fin A.rank) k) (Q : Matrix (Fin A.rank) n k), A = P * Q := by
  have hC : finrank k (LinearMap.range A.mulVecLin) = A.rank := rfl
  let b : Basis (Fin A.rank) k (LinearMap.range A.mulVecLin) := finBasisOfFinrankEq k _ hC
  let col : n → LinearMap.range A.mulVecLin := fun j =>
    ⟨A *ᵥ Pi.single j 1, LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun i l => (b l : m → k) i, Matrix.of fun l j => b.repr (col j) l, ?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range A.mulVecLin => (v : m → k) i) (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hc : ((col j : LinearMap.range A.mulVecLin) : m → k) i = A i j := by
    simp [col]
  rw [← hc, ← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem exists_mul_mul_eq_one (A : Matrix m n k) :
    ∃ (S : Matrix (Fin A.rank) m k) (T : Matrix n (Fin A.rank) k), S * A * T = 1 := by
  classical
  let b : Basis (Fin A.rank) k (LinearMap.range A.mulVecLin) := finBasisOfFinrankEq k _ rfl
  choose w hw using fun l => (b l).2
  let T : Matrix n (Fin A.rank) k := Matrix.of fun j l => w l j
  have hT : ∀ x, T *ᵥ x = ∑ l, x l • w l := fun x => by
    ext j
    simp [T, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hAT : ∀ x, (A * T) *ᵥ x = ((∑ l, x l • b l : LinearMap.range A.mulVecLin) : m → k) :=
    fun x => by
      rw [← Matrix.mulVec_mulVec, hT, Matrix.mulVec_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mulVec_smul, Submodule.coe_smul, ← hw l]
      rfl
  have hinj : LinearMap.ker (Matrix.toLin' (A * T)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∑ l, x l • b l = 0 := Subtype.ext (by
      rw [← hAT]
      exact hx)
    exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent x h1 l
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨LinearMap.toMatrix' g, T, ?_⟩
  rw [Matrix.mul_assoc, ← LinearMap.toMatrix'_toLin' (A * T), ← LinearMap.toMatrix'_comp, hg,
    LinearMap.toMatrix'_id]

theorem rank_le_of_mul_mul_eq_one {r : ℕ} (A : Matrix m n k) (S : Matrix (Fin r) m k)
    (T : Matrix n (Fin r) k) (h : S * A * T = 1) : r ≤ A.rank := by
  have h1 := Matrix.rank_one (n := Fin r) (R := k)
  rw [← h, Fintype.card_fin] at h1
  rw [← h1]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_map_eq {K : Type*} [Field K] (f : k →+* K) (A : Matrix m n k) :
    (A.map f).rank = A.rank := by
  classical
  apply le_antisymm
  · obtain ⟨P, Q, hPQ⟩ := exists_rank_factor A
    have e : A.map f = P.map f * Q.map f := by
      rw [← Matrix.map_mul]
      exact congrArg (fun M : Matrix m n k => M.map f) hPQ
    calc (A.map f).rank = (P.map f * Q.map f).rank := by rw [e]
      _ ≤ (Q.map f).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin A.rank) := Matrix.rank_le_card_height _
      _ = A.rank := Fintype.card_fin _
  · obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one A
    refine rank_le_of_mul_mul_eq_one (A.map f) (S.map f) (T.map f) ?_
    rw [← Matrix.map_mul, ← Matrix.map_mul, hST, Matrix.map_one _ f.map_zero f.map_one]

theorem rank_map_le_of_section {R F : Type*} [CommRing R] [Field F] (g : k →+* R) (ev : R →+* k)
    (hev : ∀ x, ev (g x) = x) (ι : R →+* F) (hι : Function.Injective ι) (M : Matrix m n R) :
    (M.map ev).rank ≤ (M.map ι).rank := by
  classical
  obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one (M.map ev)
  set N := S.map g * M * T.map g with hN
  have hev' : N.map ev = 1 := by
    simp only [hN, Matrix.map_mul, Matrix.map_map]
    have e1 : S.map (ev ∘ g) = S := by ext i j; simp [hev]
    have e2 : T.map (ev ∘ g) = T := by ext i j; simp [hev]
    rw [e1, e2, hST]
  have hdet : ev N.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hev', Matrix.det_one]
  have hdet0 : ι N.det ≠ 0 := by
    intro h0
    have : N.det = 0 := hι (by rw [h0, map_zero])
    rw [this, map_zero] at hdet
    exact zero_ne_one hdet
  have hunit : IsUnit (N.map ι).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 hdet0
  have hr := Matrix.rank_of_isUnit (N.map ι) ((Matrix.isUnit_iff_isUnit_det _).2 hunit)
  rw [Fintype.card_fin] at hr
  rw [← hr, hN, Matrix.map_mul, Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end B0163
