module

public import B0126.LogRatio.Construction.Counting
public import B0073.LazebnikUstimenko.Affine
public import B0073.Pairing.Gram
public import B0073.Achievability.Interpolation

@[expose] public section

namespace B0126.LogRatio

open B0073

def edgeMonomial {F : Type*} [Field F] {d s : ℕ} (col : Fin d → Fin s × Fin s) (l r : ℕ → F) :
    F :=
  ∏ t, (l (t.val + 2) ^ s) ^ (col t).1.val * r (t.val + 2) ^ (col t).2.val

def extendByZero {F : Type*} [Zero F] {d : ℕ} (z : Fin d → F) (n : ℕ) : F :=
  if h : n < d then z ⟨n, h⟩ else 0

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
abbrev Column : Type := Fin (k - 1) → Fin (baseOrder p k) × Fin (baseOrder p k)

variable (p k) in
def frobeniusMap : codingField p k →+* codingField p k :=
  iterateFrobenius (codingField p k) p (exponent p k)

theorem frobeniusMap_apply (x : codingField p k) : frobeniusMap p k x = x ^ baseOrder p k := rfl

theorem frobeniusMap_frobeniusMap (x : codingField p k) :
    frobeniusMap p k (frobeniusMap p k x) = x :=
  frobenius_frobenius x

theorem baseOrder_eq_ringChar_pow :
    ∃ e, 0 < e ∧ baseOrder p k = ringChar (codingField p k) ^ e :=
  ⟨exponent p k, exponent_pos, by rw [ringChar.eq (codingField p k) p]; rfl⟩

theorem card_codingField_eq_sq : Fintype.card (codingField p k) = baseOrder p k ^ 2 :=
  card_codingField p k

variable (p k) in
def leftSequence (c₀ : codingField p k) (z : Fin (k - 1) → codingField p k) (m : ℕ) :
    codingField p k :=
  if m = 0 then c₀ else if m = 1 then extendByZero z 0 else extendByZero z (m - 2)

variable (p k) in
def rightSequence (c₀ : codingField p k) (z : Fin (k - 1) → codingField p k) (m : ℕ) :
    codingField p k :=
  if m = 0 then c₀ else if m = 1 then 0 else frobeniusMap p k (extendByZero z (m - 2))

theorem leftSequence_eq_zero {c₀ : codingField p k} {z : Fin (k - 1) → codingField p k} {m : ℕ}
    (hm : k < m) : leftSequence p k c₀ z m = 0 := by
  unfold leftSequence extendByZero
  split_ifs <;> first | rfl | omega

theorem rightSequence_eq_zero {c₀ : codingField p k} {z : Fin (k - 1) → codingField p k} {m : ℕ}
    (hm : k < m) : rightSequence p k c₀ z m = 0 := by
  unfold rightSequence extendByZero
  split_ifs <;> first | rfl | (simp only [map_zero]) | omega

theorem coordinate_ofSequence (f : ℕ → codingField p k) (hf : ∀ m, k < m → f m = 0) :
    coordinate (fun i : Fin (k + 1) => f i) = f := by
  funext m
  rw [coordinate_restrict]
  split_ifs with h
  · rfl
  · exact (hf m (by omega)).symm

theorem leftSequence_zero (c₀ : codingField p k) (z : Fin (k - 1) → codingField p k) :
    leftSequence p k c₀ z 0 = c₀ := rfl

theorem leftSequence_add_two (c₀ : codingField p k) (z : Fin (k - 1) → codingField p k)
    (t : Fin (k - 1)) : leftSequence p k c₀ z (t.val + 2) = z t := by
  unfold leftSequence extendByZero
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
  rfl

theorem rightSequence_zero (c₀ : codingField p k) (z : Fin (k - 1) → codingField p k) :
    rightSequence p k c₀ z 0 = c₀ := rfl

theorem rightSequence_add_two (c₀ : codingField p k) (z : Fin (k - 1) → codingField p k)
    (t : Fin (k - 1)) : rightSequence p k c₀ z (t.val + 2) = frobeniusMap p k (z t) := by
  unfold rightSequence extendByZero
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
  rfl

variable (p k) in
def leftPoint (i : Fin (fieldOrder p k)) (z : Fin (k - 1) → codingField p k) : LeftVertex p k :=
  ⟨fun m => leftSequence p k (label p k i ^ baseOrder p k) z m, by
    rw [coordinate_ofSequence (leftSequence p k (label p k i ^ baseOrder p k) z)
      fun m hm => leftSequence_eq_zero hm]
    rfl⟩

theorem coordinate_leftPoint (i : Fin (fieldOrder p k)) (z : Fin (k - 1) → codingField p k) :
    coordinate (leftPoint p k i z).1 = leftSequence p k (label p k i ^ baseOrder p k) z :=
  coordinate_ofSequence _ fun _ hm => leftSequence_eq_zero hm

theorem colorIndex_leftPoint (i : Fin (fieldOrder p k)) (z : Fin (k - 1) → codingField p k) :
    colorIndex p k (.inl (leftPoint p k i z)) = i := by
  show (label p k).symm (coordinate (leftPoint p k i z).1 0 ^ baseOrder p k) = i
  rw [coordinate_leftPoint, leftSequence_zero, frobenius_frobenius, Equiv.symm_apply_apply]

variable (p k) in
def rightPoint (j : Fin (fieldOrder p k)) (z : Fin (k - 1) → codingField p k) :
    RightVertex p k :=
  ⟨fun m => rightSequence p k (label p k j) z m, by
    rw [coordinate_ofSequence (rightSequence p k (label p k j) z)
      fun m hm => rightSequence_eq_zero hm]
    rfl⟩

theorem coordinate_rightPoint (j : Fin (fieldOrder p k)) (z : Fin (k - 1) → codingField p k) :
    coordinate (rightPoint p k j z).1 = rightSequence p k (label p k j) z :=
  coordinate_ofSequence _ fun _ hm => rightSequence_eq_zero hm

theorem colorIndex_rightPoint (j : Fin (fieldOrder p k)) (z : Fin (k - 1) → codingField p k) :
    colorIndex p k (.inr (rightPoint p k j z)) = j := by
  show (label p k).symm (coordinate (rightPoint p k j z).1 0) = j
  rw [coordinate_rightPoint, rightSequence_zero, Equiv.symm_apply_apply]

theorem leftPoint_coordinates (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) (l : LeftFiber p k i) :
    leftPoint p k i (fun t => coordinate l.1.1 (t.val + 2)) = l.1 := by
  apply Subtype.ext
  apply eq_of_coordinate_eq
  intro m hm
  rw [coordinate_leftPoint]
  unfold leftSequence extendByZero
  split_ifs with h0 h1 h2 h3
  · subst h0
    exact (color_eq_of_colorIndex_inl l.2).symm
  · subst h1
    exact l.1.2.symm
  · omega
  · show coordinate l.1.1 (m - 2 + 2) = _
    rw [Nat.sub_add_cancel (by omega)]
  · omega

theorem rightPoint_coordinates (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) (r : RightFiber p k j) :
    rightPoint p k j (fun t => frobeniusMap p k (coordinate r.1.1 (t.val + 2))) = r.1 := by
  apply Subtype.ext
  apply eq_of_coordinate_eq
  intro m hm
  rw [coordinate_rightPoint]
  unfold rightSequence extendByZero
  split_ifs with h0 h1 h2
  · subst h0
    exact (color_eq_of_colorIndex_inr r.2).symm
  · subst h1
    exact r.1.2.symm
  · show frobeniusMap p k (frobeniusMap p k (coordinate r.1.1 (m - 2 + 2))) = _
    rw [frobeniusMap_frobeniusMap, Nat.sub_add_cancel (by omega)]
  · omega

variable (p k) in
def leftCoordinates (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) :
    (Fin (k - 1) → codingField p k) ≃ LeftFiber p k i where
  toFun z := ⟨leftPoint p k i z, colorIndex_leftPoint i z⟩
  invFun l t := coordinate l.1.1 (t.val + 2)
  left_inv z := by
    funext t
    show coordinate (leftPoint p k i z).1 (t.val + 2) = z t
    rw [coordinate_leftPoint, leftSequence_add_two]
  right_inv l := Subtype.ext (leftPoint_coordinates hk i l)

variable (p k) in
def rightCoordinates (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) :
    (Fin (k - 1) → codingField p k) ≃ RightFiber p k j where
  toFun z := ⟨rightPoint p k j z, colorIndex_rightPoint j z⟩
  invFun r t := frobeniusMap p k (coordinate r.1.1 (t.val + 2))
  left_inv z := by
    funext t
    show frobeniusMap p k (coordinate (rightPoint p k j z).1 (t.val + 2)) = z t
    rw [coordinate_rightPoint, rightSequence_add_two, frobeniusMap_frobeniusMap]
  right_inv r := Subtype.ext (rightPoint_coordinates hk j r)

theorem rightCoordinates_symm_apply (hk : 2 ≤ k) (j : Fin (fieldOrder p k))
    (r : RightFiber p k j) (t : Fin (k - 1)) :
    (rightCoordinates p k hk j).symm r t = frobeniusMap p k (coordinate r.1.1 (t.val + 2)) := rfl

theorem coordinate_leftCoordinates (hk : 2 ≤ k) (i : Fin (fieldOrder p k))
    (z : Fin (k - 1) → codingField p k) :
    coordinate (leftCoordinates p k hk i z).1.1 =
      leftSequence p k (label p k i ^ baseOrder p k) z :=
  coordinate_leftPoint i z

theorem coordinate_rightCoordinates (hk : 2 ≤ k) (j : Fin (fieldOrder p k))
    (z : Fin (k - 1) → codingField p k) :
    coordinate (rightCoordinates p k hk j z).1.1 = rightSequence p k (label p k j) z :=
  coordinate_rightPoint j z

variable (p k) in
def leftTransform (i : Fin (fieldOrder p k)) (y : codingField p k) :
    Matrix (LeftFiber p k i) (Column p k) (codingField p k) :=
  Matrix.of fun l col => edgeMonomial col (coordinate l.1.1) (rightNeighbor (coordinate l.1.1) y)

variable (p k) in
def rightTransform (j : Fin (fieldOrder p k)) (ξ : codingField p k) :
    Matrix (RightFiber p k j) (Column p k) (codingField p k) :=
  Matrix.of fun r col =>
    edgeMonomial col (leftNeighbor (coordinate r.1.1) (frobeniusMap p k ξ)) (coordinate r.1.1)

variable (p k) in
def leftCoefficient (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) (y : codingField p k)
    (t : Fin (k - 1)) (z : Fin (k - 1) → codingField p k) : codingField p k :=
  rightNeighbor (coordinate (leftCoordinates p k hk i z).1.1) y (t.val + 2) + z t

variable (p k) in
def rightCoefficient (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) (ξ : codingField p k)
    (t : Fin (k - 1)) (z : Fin (k - 1) → codingField p k) : codingField p k :=
  frobeniusMap p k (leftNeighbor (coordinate (rightCoordinates p k hk j z).1.1)
    (frobeniusMap p k ξ) (t.val + 2)) + z t

theorem leftCoefficient_causal (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) (y : codingField p k)
    (t : Fin (k - 1)) (z z' : Fin (k - 1) → codingField p k) (h : ∀ j, j < t → z j = z' j) :
    leftCoefficient p k hk i y t z = leftCoefficient p k hk i y t z' := by
  unfold leftCoefficient
  have hz : ∀ w : Fin (k - 1) → codingField p k,
      w t = coordinate (leftCoordinates p k hk i w).1.1 (t.val + 2) := by
    intro w
    rw [coordinate_leftCoordinates, leftSequence_add_two]
  rw [hz z, hz z', rightNeighbor_add_self, rightNeighbor_add_self]
  have hseq : ∀ m ≤ t.val, coordinate (leftCoordinates p k hk i z).1.1 m =
      coordinate (leftCoordinates p k hk i z').1.1 m := by
    intro m hm
    rw [coordinate_leftCoordinates, coordinate_leftCoordinates]
    unfold leftSequence extendByZero
    split_ifs <;> first
      | rfl
      | omega
      | exact h ⟨0, by omega⟩ (by show 0 < t.val; omega)
      | exact h ⟨m - 2, by omega⟩ (by show m - 2 < t.val; omega)
  rw [hseq t.val le_rfl, hseq 0 (Nat.zero_le _), rightNeighbor_congr y t.val hseq]

theorem rightCoefficient_causal (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) (ξ : codingField p k)
    (t : Fin (k - 1)) (z z' : Fin (k - 1) → codingField p k) (h : ∀ i, i < t → z i = z' i) :
    rightCoefficient p k hk j ξ t z = rightCoefficient p k hk j ξ t z' := by
  unfold rightCoefficient
  have hz : ∀ w : Fin (k - 1) → codingField p k,
      w t = frobeniusMap p k (coordinate (rightCoordinates p k hk j w).1.1 (t.val + 2)) := by
    intro w
    rw [coordinate_rightCoordinates, rightSequence_add_two, frobeniusMap_frobeniusMap]
  rw [hz z, hz z', ← map_add, ← map_add, leftNeighbor_add_self, leftNeighbor_add_self]
  have hseq : ∀ m, (m ≤ max t.val 2 ∧ 1 ≤ t.val ∨ m ≤ t.val) →
      coordinate (rightCoordinates p k hk j z).1.1 m =
        coordinate (rightCoordinates p k hk j z').1.1 m := by
    intro m hm
    rw [coordinate_rightCoordinates, coordinate_rightCoordinates]
    unfold rightSequence extendByZero
    split_ifs <;> first
      | rfl
      | omega
      | rw [h ⟨m - 2, by omega⟩ (by show m - 2 < t.val; omega)]
  congr 1
  split_ifs with hc
  · rcases Nat.eq_zero_or_pos t.val with ht | ht
    · rw [ht]
      rw [hseq 0 (Or.inr (Nat.zero_le _))]
      rfl
    · rw [hseq 0 (Or.inr (Nat.zero_le _)),
        leftNeighbor_congr _ t.val fun i hi => hseq i (Or.inl ⟨hi, ht⟩)]
  · rw [hseq t.val (Or.inr le_rfl)]

theorem leftTransform_eq (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) (y : codingField p k) :
    leftTransform p k i y = (twistedMonomialMatrix (baseOrder p k) (k - 1)
      (leftCoefficient p k hk i y)).submatrix (leftCoordinates p k hk i).symm id := by
  ext l col
  simp only [leftTransform, twistedMonomialMatrix, Matrix.submatrix_apply, Matrix.of_apply,
    edgeMonomial, leftCoefficient, Equiv.apply_symm_apply, add_sub_cancel_right, id]
  rfl

theorem rightTransform_eq (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) (ξ : codingField p k) :
    rightTransform p k j ξ = (twistedMonomialMatrix (baseOrder p k) (k - 1)
      (rightCoefficient p k hk j ξ)).submatrix (rightCoordinates p k hk j).symm
        (Equiv.piCongrRight fun _ => Equiv.prodComm _ _) := by
  ext r col
  simp only [rightTransform, twistedMonomialMatrix, Matrix.submatrix_apply, Matrix.of_apply,
    edgeMonomial, rightCoefficient, Equiv.apply_symm_apply, add_sub_cancel_right,
    Equiv.piCongrRight_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  have h : ((rightCoordinates p k hk j).symm r t) ^ baseOrder p k =
      coordinate r.1.1 (t.val + 2) := by
    rw [rightCoordinates_symm_apply, ← frobeniusMap_apply, frobeniusMap_frobeniusMap]
  rw [h, mul_comm]
  rfl

theorem twisted_inverse {c : Fin (k - 1) → (Fin (k - 1) → codingField p k) → codingField p k}
    (hc : ∀ i z z', (∀ j, j < i → z j = z' j) → c i z = c i z') :
    inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) *
        (twistedMonomialMatrix (baseOrder p k) (k - 1) c).transpose *
          twistedMonomialMatrix (baseOrder p k) (k - 1) c = 1 ∧
      twistedMonomialMatrix (baseOrder p k) (k - 1) c *
        (inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) *
          (twistedMonomialMatrix (baseOrder p k) (k - 1) c).transpose) = 1 := by
  have hs := baseOrder_eq_ringChar_pow (p := p) (k := k)
  have hG := transpose_mul_twistedMonomialMatrix hs card_codingField_eq_sq c hc
  have h1 : inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) *
      (twistedMonomialMatrix (baseOrder p k) (k - 1) c).transpose *
        twistedMonomialMatrix (baseOrder p k) (k - 1) c = 1 := by
    rw [Matrix.mul_assoc, hG, inversePairingMatrix_mul (two_le_of_eq_ringChar_pow hs)]
  refine ⟨h1, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ ?_).mp h1⟩
  simp [card_codingField_eq_sq, sq]

theorem submatrix_inverse {ι κ Z C : Type*} [Fintype ι] [Fintype Z] [Fintype C] [Fintype κ]
    [DecidableEq ι] [DecidableEq Z] [DecidableEq C] [DecidableEq κ]
    {R : Type*} [CommRing R] {V : Matrix Z C R} {U : Matrix C Z R} (h₁ : U * V = 1)
    (h₂ : V * U = 1) (e : ι ≃ Z) (σ : κ ≃ C) :
    U.submatrix σ e * V.submatrix e σ = 1 ∧ V.submatrix e σ * U.submatrix σ e = 1 := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h₁, h₂,
    Matrix.submatrix_one_equiv, Matrix.submatrix_one_equiv]
  exact ⟨rfl, rfl⟩

variable (p k) in
def leftInverse (i : Fin (fieldOrder p k)) (y : codingField p k) :
    Matrix (Column p k) (LeftFiber p k i) (codingField p k) :=
  inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) * (leftTransform p k i y).transpose

variable (p k) in
def rightInverse (j : Fin (fieldOrder p k)) (ξ : codingField p k) :
    Matrix (Column p k) (RightFiber p k j) (codingField p k) :=
  (inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1)).submatrix
      (Equiv.piCongrRight fun _ => Equiv.prodComm _ _)
      (Equiv.piCongrRight fun _ => Equiv.prodComm _ _) * (rightTransform p k j ξ).transpose

theorem leftInverse_mul (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) (y : codingField p k) :
    leftInverse p k i y * leftTransform p k i y = 1 ∧
      leftTransform p k i y * leftInverse p k i y = 1 := by
  have h := twisted_inverse (leftCoefficient_causal hk i y)
  have h' := submatrix_inverse h.1 h.2 (leftCoordinates p k hk i).symm (Equiv.refl _)
  have he : leftInverse p k i y =
      (inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) *
        (twistedMonomialMatrix (baseOrder p k) (k - 1)
          (leftCoefficient p k hk i y)).transpose).submatrix
        (Equiv.refl _) (leftCoordinates p k hk i).symm := by
    rw [leftInverse, leftTransform_eq hk, Matrix.transpose_submatrix,
      ← Matrix.submatrix_id_id (inversePairingMatrix _ _ _)]
    exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
  rw [he, leftTransform_eq hk]
  exact h'

theorem rightInverse_mul (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) (ξ : codingField p k) :
    rightInverse p k j ξ * rightTransform p k j ξ = 1 ∧
      rightTransform p k j ξ * rightInverse p k j ξ = 1 := by
  have h := twisted_inverse (rightCoefficient_causal hk j ξ)
  set σ : Column p k ≃ Column p k := Equiv.piCongrRight fun _ => Equiv.prodComm _ _
  have h' := submatrix_inverse h.1 h.2 (rightCoordinates p k hk j).symm σ
  have he : rightInverse p k j ξ = (inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) *
      (twistedMonomialMatrix (baseOrder p k) (k - 1)
        (rightCoefficient p k hk j ξ)).transpose).submatrix σ (rightCoordinates p k hk j).symm := by
    rw [rightInverse, rightTransform_eq hk, Matrix.transpose_submatrix]
    exact Matrix.submatrix_mul_equiv _ _ _ σ _
  rw [he, rightTransform_eq hk]
  exact h'

end

end Construction

end B0126.LogRatio
