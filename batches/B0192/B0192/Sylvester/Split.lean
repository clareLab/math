module

public import B0192.Sylvester.Stabilization

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

def SplitNullity (A : Matrix ι κ R) : Prop :=
  ∀ (n : ℕ) (X : Matrix κ (Fin n) R), A * X = 0 →
    ∀ C : Matrix κ ι R, A * C = 1 → Fintype.card ι + innerRank X ≤ Fintype.card κ

def NullityBound (P : Prop) (A : Matrix ι κ R) : Prop :=
  SplitNullity A ∧ (P → SatisfiesNullity A)

def SplitRankCondition (R : Type*) [Ring R] : Prop :=
  ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β], ∀ A : Matrix α β R, SplitNullity A

omit [DecidableEq κ] in
theorem SatisfiesNullity.bound {A : Matrix ι κ R} (ha : SatisfiesNullity A) (P : Prop) :
    NullityBound P A :=
  ⟨fun n X hx => (ha n X hx).2, fun _ => ha⟩

theorem NullityBound.of_equivalent {P : Prop} {A B : Matrix ι κ R}
    (h : NullityBound P B) (U L : Matrix ι ι R) (V T : Matrix κ κ R)
    (hu : L * U = 1) (hv : T * V = 1) (he : A = U * B * V) : NullityBound P A := by
  refine ⟨fun n X hx C hc => ?_, fun hp => (h.2 hp).of_equivalent U V L T hu hv he rfl rfl⟩
  have hb : B * (V * X) = 0 := by
    have hh := congrArg (L * ·) hx
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_zero] at hh
    exact hh
  have hd : B * (V * C * U) = 1 := by
    have hh := congrArg (fun M => L * M * U) hc
    rw [he, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hu,
      Matrix.one_mul, Matrix.mul_one, hu] at hh
    simpa only [Matrix.mul_assoc] using hh
  have hl := innerRank_mul_le_right T (V * X)
  rw [← Matrix.mul_assoc, hv, Matrix.one_mul] at hl
  exact (Nat.add_le_add_left hl _).trans (h.1 n _ hb _ hd)

omit [DecidableEq κ] in
theorem NullityBound.of_stabilization {P : Prop} {A : Matrix ι κ R}
    (hs : P → SplitRankCondition R)
    (h : NullityBound P (fromBlocks A 0 0 (1 : Matrix μ μ R))) : NullityBound P A := by
  have he : SplitNullity A := by
    intro n X hx C hc
    have hn := h.1 n (fromRows X 0) (by simp [fromBlocks_mul_fromRows, hx])
      (fromBlocks C 0 0 1) (by simp [fromBlocks_multiply, hc, fromBlocks_one])
    rw [Fintype.card_sum, Fintype.card_sum] at hn
    have hl := innerRank_le_fromRows_left X (0 : Matrix μ (Fin n) R)
    omega
  refine ⟨he, fun hp n X hx => ⟨?_, he n X hx⟩⟩
  let M := fromBlocks A 0 0 (1 : Matrix μ μ R)
  have hn : innerRank M + innerRank (fromRows X (0 : Matrix μ (Fin n) R)) ≤
      Fintype.card (κ ⊕ μ) := (h.2 hp n _ (by simp [fromBlocks_mul_fromRows, hx])).1
  obtain ⟨r, L, Q, hr, hq⟩ := exists_eq_mul_innerRank M
  let Y := L.submatrix Sum.inr id
  let Z := Q.submatrix id Sum.inl
  let T := Q.submatrix id Sum.inr
  have ht : Y * T = 1 := by
    ext a b
    exact (congrArg (fun C => C (.inr a) (.inr b)) hq).symm
  have hz : Y * Z = 0 := by
    ext a b
    exact (congrArg (fun C => C (.inr a) (.inl b)) hq).symm
  have ha : A = L.submatrix Sum.inl id * Z := by
    ext a b
    exact congrArg (fun C => C (.inl a) (.inl b)) hq
  let e := (Fintype.equivFin κ).symm
  have hz' : Y * Z.submatrix (Equiv.refl _) e = 0 := by
    ext a b
    exact congrArg (fun C => C a (e b)) hz
  have hh := hs hp Y _ _ hz' T ht
  rw [innerRank_submatrix_equiv Z (Equiv.refl _) e, Fintype.card_fin] at hh
  have hl := innerRank_le_fromRows_left X (0 : Matrix μ (Fin n) R)
  have hm : innerRank A ≤ innerRank Z := by rw [ha]; exact innerRank_mul_le_right _ _
  rw [Fintype.card_sum] at hn
  omega

theorem NullityBound.of_product {P : Prop} (hs : P → SplitRankCondition R)
    (B : Matrix ι μ R) (C : Matrix μ κ R)
    (h : NullityBound P (fromBlocks 0 B (-C) (1 : Matrix μ μ R))) :
    NullityBound P (B * C) := by
  apply NullityBound.of_stabilization (μ := μ) hs
  refine h.of_equivalent (fromBlocks 1 (-B) 0 1) (fromBlocks 1 B 0 1)
    (fromBlocks 1 0 C 1) (fromBlocks 1 0 (-C) 1) ?_ ?_ ?_
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply]

end B0192
