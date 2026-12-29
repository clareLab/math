module

public import B0177.Rank.Field
public import Mathlib.RingTheory.Idempotents

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u v

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

theorem map_directSum_of_map_zero {f : R → S} (hf : f 0 = 0) {m n s t : ℕ} (A : RM R m n)
    (B : RM R s t) : (directSum A B).map f = directSum (A.map f) (B.map f) := by
  rw [directSum, directSum, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ hf]

theorem map_upperTriangular_of_map_zero {f : R → S} (hf : f 0 = 0) {m n s t : ℕ}
    (A : RM R m n) (C : RM R m t) (B : RM R s t) :
    (upperTriangular A C B).map f = upperTriangular (A.map f) (C.map f) (B.map f) := by
  rw [upperTriangular, upperTriangular, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ hf]

theorem map_mul_of_nonUnitalRingHom (f : R →ₙ+* S) {l m n : ℕ} (A : RM R l m) (B : RM R m n) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

theorem map_one_of_nonUnitalRingHom (f : R →ₙ+* S) :
    (1 : RM R 1 1).map f = Matrix.of fun _ _ => f 1 := by
  ext i j
  rw [Subsingleton.elim i j]
  simp

def SylvesterRank.comapScaled (s : SylvesterRank S) (f : R →ₙ+* S)
    (hpos : 0 < s.rankOf (f 1)) : SylvesterRank R where
  rank A := s.rank (A.map f) / s.rankOf (f 1)
  rank_nonneg A := div_nonneg (s.rank_nonneg _) hpos.le
  rank_zero m n := by rw [Matrix.map_zero _ (map_zero f), s.rank_zero, zero_div]
  rank_one := by
    rw [map_one_of_nonUnitalRingHom]
    exact div_self hpos.ne'
  rank_mul_le_left A B := by
    rw [map_mul_of_nonUnitalRingHom]
    exact div_le_div_of_nonneg_right (s.rank_mul_le_left _ _) hpos.le
  rank_mul_le_right A B := by
    rw [map_mul_of_nonUnitalRingHom]
    exact div_le_div_of_nonneg_right (s.rank_mul_le_right _ _) hpos.le
  rank_directSum A B := by
    rw [map_directSum_of_map_zero (map_zero f), s.rank_directSum, add_div]
  le_rank_upperTriangular A C B := by
    rw [map_upperTriangular_of_map_zero (map_zero f), ← add_div]
    exact div_le_div_of_nonneg_right (s.le_rank_upperTriangular _ _ _) hpos.le

theorem SylvesterRank.comapScaled_rank (s : SylvesterRank S) (f : R →ₙ+* S)
    (hpos : 0 < s.rankOf (f 1)) {m n : ℕ} (A : RM R m n) :
    (s.comapScaled f hpos).rank A = s.rank (A.map f) / s.rankOf (f 1) := rfl

theorem SylvesterRank.comapScaled_isFaithful (s : SylvesterRank S) (f : R →ₙ+* S)
    (hpos : 0 < s.rankOf (f 1)) (hs : s.IsFaithful) (hf : Function.Injective f) :
    (s.comapScaled f hpos).IsFaithful := by
  intro m n A hA
  rw [comapScaled_rank, div_eq_zero_iff] at hA
  rcases hA with hA | hA
  · have h := hs _ hA
    ext i j
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at h'
    exact hf (h'.trans (map_zero f).symm)
  · exact absurd hA hpos.ne'

section Corner

variable {E : Type u} [Ring E] {e : E} (he : IsIdempotentElem e)

def cornerVal : he.Corner →ₙ+* E where
  toFun := Subtype.val
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cornerVal_one : cornerVal he 1 = e := rfl

theorem cornerVal_injective : Function.Injective (cornerVal he) := Subtype.val_injective

include he in
theorem mem_corner {x : E} (h₁ : e * x = x) (h₂ : x * e = x) : x ∈ Subsemigroup.corner e :=
  (Subsemigroup.mem_corner_iff he).2 ⟨h₁, h₂⟩

section Algebra

variable (K : Type v) [CommSemiring K] [Algebra K E]

def cornerAlgebraMap : K →+* he.Corner where
  toFun c := ⟨algebraMap K E c * e, mem_corner he
    (by rw [← mul_assoc, ← Algebra.commutes, mul_assoc, he.eq])
    (by rw [mul_assoc, he.eq])⟩
  map_one' := by
    apply Subtype.ext
    show algebraMap K E 1 * e = e
    rw [map_one, one_mul]
  map_mul' c d := by
    apply Subtype.ext
    show algebraMap K E (c * d) * e = algebraMap K E c * e * (algebraMap K E d * e)
    rw [map_mul, mul_assoc (algebraMap K E c) e, ← mul_assoc e, ← Algebra.commutes d e,
      mul_assoc (algebraMap K E d) e e, he.eq, mul_assoc]
  map_zero' := by
    apply Subtype.ext
    show algebraMap K E 0 * e = 0
    rw [map_zero, zero_mul]
  map_add' c d := by
    apply Subtype.ext
    show algebraMap K E (c + d) * e = algebraMap K E c * e + algebraMap K E d * e
    rw [map_add, add_mul]

theorem cornerAlgebraMap_val (c : K) : (cornerAlgebraMap he K c).val = algebraMap K E c * e :=
  rfl

abbrev cornerAlgebra : Algebra K he.Corner :=
  RingHom.toAlgebra' (cornerAlgebraMap he K) (fun c x => by
    have hx := (Subsemigroup.mem_corner_iff he).1 x.2
    apply Subtype.ext
    show algebraMap K E c * e * x.val = x.val * (algebraMap K E c * e)
    rw [mul_assoc, hx.1, ← mul_assoc, ← Algebra.commutes, mul_assoc, hx.2])

end Algebra

end Corner

end B0177
