module

public import B0177.Rank.Corner
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u

variable {T E A : Type u} [Ring T] [Ring E] [Ring A] (s : T →+* E) (emb : A →ₙ+* T)
  {a eS : T} {w : E}

theorem isIdempotentElem_map {x : T} (hx : x * x = x) : IsIdempotentElem (s x) := by
  rw [IsIdempotentElem, ← map_mul, hx]

section Hom

variable (he : eS * eS = eS) (hq : emb 1 * a = a) (ha : a * eS = a) (hw₁ : w * s a = s eS)
  (hw₂ : s a * w = s (emb 1))

def cornerFactor : E := s eS * w * s (emb 1)

include he hq hw₁ in
theorem cornerFactor_mul : cornerFactor s emb (eS := eS) (w := w) * s a = s eS := by
  rw [cornerFactor, mul_assoc, ← map_mul, hq, mul_assoc, hw₁, ← map_mul, he]

include ha hw₂ in
theorem mul_cornerFactor : s a * cornerFactor s emb (eS := eS) (w := w) = s (emb 1) := by
  rw [cornerFactor, ← mul_assoc, ← mul_assoc, ← map_mul, ha, hw₂, ← map_mul, ← map_mul, one_mul]

include he in
theorem idem_mul_cornerFactor :
    s eS * cornerFactor s emb (eS := eS) (w := w) = cornerFactor s emb (eS := eS) (w := w) := by
  rw [cornerFactor, ← mul_assoc, ← mul_assoc, ← map_mul, he]

theorem cornerFactor_mul_emb_one :
    cornerFactor s emb (eS := eS) (w := w) * s (emb 1) =
      cornerFactor s emb (eS := eS) (w := w) := by
  rw [cornerFactor, mul_assoc, ← map_mul, ← map_mul, one_mul]

include he ha in
theorem mem_corner_cornerFactor (x : A) :
    cornerFactor s emb (eS := eS) (w := w) * s (emb x) * s a ∈ Subsemigroup.corner (s eS) :=
  mem_corner (isIdempotentElem_map s he)
    (by rw [← mul_assoc, ← mul_assoc, idem_mul_cornerFactor s emb he])
    (by rw [mul_assoc, ← map_mul, ha])

def cornerHom : A →+* (isIdempotentElem_map s he).Corner where
  toFun x := ⟨cornerFactor s emb (eS := eS) (w := w) * s (emb x) * s a,
    mem_corner_cornerFactor s emb he ha x⟩
  map_one' := by
    apply Subtype.ext
    show cornerFactor s emb (eS := eS) (w := w) * s (emb 1) * s a = s eS
    rw [cornerFactor_mul_emb_one, cornerFactor_mul s emb he hq hw₁]
  map_mul' x y := by
    apply Subtype.ext
    show cornerFactor s emb (eS := eS) (w := w) * s (emb (x * y)) * s a =
      cornerFactor s emb (eS := eS) (w := w) * s (emb x) * s a *
        (cornerFactor s emb (eS := eS) (w := w) * s (emb y) * s a)
    have h : s (emb x) * s a * (cornerFactor s emb (eS := eS) (w := w) * s (emb y)) =
        s (emb (x * y)) := by
      rw [← mul_assoc, mul_assoc (s (emb x)), mul_cornerFactor s emb ha hw₂, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, mul_one]
    rw [← h]
    noncomm_ring
  map_zero' := by
    apply Subtype.ext
    show cornerFactor s emb (eS := eS) (w := w) * s (emb 0) * s a = 0
    rw [map_zero, map_zero, mul_zero, zero_mul]
  map_add' x y := by
    apply Subtype.ext
    show cornerFactor s emb (eS := eS) (w := w) * s (emb (x + y)) * s a =
      cornerFactor s emb (eS := eS) (w := w) * s (emb x) * s a +
        cornerFactor s emb (eS := eS) (w := w) * s (emb y) * s a
    rw [map_add, map_add, mul_add, add_mul]

theorem cornerHom_val (x : A) :
    (cornerHom s emb he hq ha hw₁ hw₂ x).val =
      cornerFactor s emb (eS := eS) (w := w) * s (emb x) * s a := rfl

theorem cornerHom_val_of_mul {x : A} {y : T} (hy : emb x * a = a * y) (hy' : eS * y = y) :
    (cornerHom s emb he hq ha hw₁ hw₂ x).val = s y := by
  rw [cornerHom_val, mul_assoc, ← map_mul, hy, map_mul, ← mul_assoc,
    cornerFactor_mul s emb he hq hw₁, ← map_mul, hy']

theorem rank_map_cornerHom (ρ : SylvesterRank E) {m n : ℕ} (X : RM A m n) :
    ρ.rank ((X.map (cornerHom s emb he hq ha hw₁ hw₂)).map (cornerVal _)) =
      ρ.rank ((X.map emb).map s) := by
  have h₁ : (X.map (cornerHom s emb he hq ha hw₁ hw₂)).map (cornerVal _) =
      Matrix.diagonal (fun _ => cornerFactor s emb (eS := eS) (w := w)) * (X.map emb).map s *
        Matrix.diagonal (fun _ => s a) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rfl
  have h₂ : (X.map emb).map s = Matrix.diagonal (fun _ => s a) *
      ((X.map (cornerHom s emb he hq ha hw₁ hw₂)).map (cornerVal _)) *
        Matrix.diagonal (fun _ => cornerFactor s emb (eS := eS) (w := w)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    show s (emb (X i j)) = s a * (cornerFactor s emb (eS := eS) (w := w) * s (emb (X i j)) * s a) *
      cornerFactor s emb (eS := eS) (w := w)
    rw [← mul_assoc, ← mul_assoc, mul_cornerFactor s emb ha hw₂, mul_assoc,
      mul_cornerFactor s emb ha hw₂, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      one_mul, mul_one]
  refine le_antisymm ?_ ?_
  · rw [h₁]
    exact (ρ.rank_mul_le_left _ _).trans (ρ.rank_mul_le_right _ _)
  · conv_lhs => rw [h₂]
    exact (ρ.rank_mul_le_left _ _).trans (ρ.rank_mul_le_right _ _)

end Hom

end B0177
