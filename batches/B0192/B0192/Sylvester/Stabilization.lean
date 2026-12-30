module

public import B0192.Sylvester.Domain

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ μ σ : Type*}

def SatisfiesNullity [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι κ R) : Prop :=
  ∀ (p : ℕ) (B : Matrix κ (Fin p) R), A * B = 0 →
    innerRank A + innerRank B ≤ Fintype.card κ ∧
    ∀ C : Matrix κ ι R, A * C = 1 → Fintype.card ι + innerRank B ≤ Fintype.card κ

theorem IsSylvesterDomain.satisfiesNullity (h : IsSylvesterDomain R)
    [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι κ R) :
    SatisfiesNullity A := by
  intro p B hb
  have hn := h.nullity hb
  refine ⟨hn, fun C hc => ?_⟩
  have he := innerRank_mul_le_left A C
  rw [hc, h.innerRank_one] at he
  omega

theorem satisfiesNullity_of_injective [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι κ R}
    (hi : ∀ (p : ℕ) (B : Matrix κ (Fin p) R), A * B = 0 → B = 0)
    (hs : ∀ C : Matrix κ ι R, A * C = 1 → Fintype.card ι ≤ Fintype.card κ) :
    SatisfiesNullity A := by
  intro p B hb
  rw [hi p B hb, innerRank_zero, add_zero, add_zero]
  exact ⟨innerRank_le_width A, hs⟩

theorem SatisfiesNullity.of_equivalent
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] [Fintype σ]
    {A : Matrix ι κ R} {B : Matrix μ σ R} (h : SatisfiesNullity B)
    (P : Matrix ι μ R) (Q : Matrix σ κ R) (L : Matrix μ ι R) (T : Matrix κ σ R)
    (hP : L * P = 1) (hQ : T * Q = 1) (ha : A = P * B * Q)
    (hi : Fintype.card ι = Fintype.card μ) (hk : Fintype.card κ = Fintype.card σ) :
    SatisfiesNullity A := by
  intro n X hx
  have hb : B * (Q * X) = 0 := by
    have he := congrArg (L * ·) hx
    rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_zero] at he
    exact he
  obtain ⟨hn, hs⟩ := h n _ hb
  have hl : innerRank X ≤ innerRank (Q * X) := by
    have he := innerRank_mul_le_right T (Q * X)
    rwa [← Matrix.mul_assoc, hQ, Matrix.one_mul] at he
  have hr : innerRank A ≤ innerRank B := by
    rw [ha]
    exact (innerRank_mul_le_left _ _).trans (innerRank_mul_le_right _ _)
  refine ⟨by omega, fun C hc => ?_⟩
  have he : B * (Q * C * P) = 1 := by
    have he := congrArg (fun M => L * M * P) hc
    rw [ha, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L,
      hP, Matrix.one_mul, Matrix.mul_one, hP] at he
    simpa only [Matrix.mul_assoc] using he
  have := hs _ he
  omega

theorem split_nullity_of_stabilization {p : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι κ R} {B : Matrix κ (Fin p) R} {C : Matrix κ ι R}
    (hb : A * B = 0) (hc : A * C = 1) (d : ℕ)
    (h : SatisfiesNullity (fromBlocks A 0 0 (1 : Matrix (Fin d) (Fin d) R))) :
    Fintype.card ι + innerRank B ≤ Fintype.card κ := by
  have hn := (h p (fromRows B 0) (by simp [fromBlocks_mul_fromRows, hb])).2
    (fromBlocks C 0 0 1) (by simp [fromBlocks_multiply, hc, fromBlocks_one])
  rw [Fintype.card_sum, Fintype.card_sum] at hn
  have hl := innerRank_le_fromRows_left B (0 : Matrix (Fin d) (Fin p) R)
  omega

theorem isSylvesterDomain_of_stabilization [Nontrivial R]
    (h : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R), ∃ d : ℕ,
      SatisfiesNullity (fromBlocks A 0 0 (1 : Matrix (Fin d) (Fin d) R))) :
    IsSylvesterDomain R := by
  refine ⟨inferInstance, fun m n p A B hab => ?_⟩
  obtain ⟨d, hd⟩ := h m n A
  let M := fromBlocks A 0 0 (1 : Matrix (Fin d) (Fin d) R)
  have hn : innerRank M + innerRank (fromRows B (0 : Matrix (Fin d) (Fin p) R)) ≤
      Fintype.card (Fin n ⊕ Fin d) :=
    (hd p _ (by simp [fromBlocks_mul_fromRows, hab])).1
  obtain ⟨r, P, Q, hr, hpq⟩ := exists_eq_mul_innerRank M
  let Y := P.submatrix Sum.inr _root_.id
  let Z := Q.submatrix _root_.id Sum.inl
  let T := Q.submatrix _root_.id Sum.inr
  have he : Y * T = 1 := by
    ext a b
    exact (congrArg (fun X => X (.inr a) (.inr b)) hpq).symm
  have hz : Y * Z = 0 := by
    ext a b
    exact (congrArg (fun X => X (.inr a) (.inl b)) hpq).symm
  have ha : A = P.submatrix Sum.inl _root_.id * Z := by
    ext a b
    exact congrArg (fun X => X (.inl a) (.inl b)) hpq
  obtain ⟨c, hc⟩ := h d r Y
  have hh := split_nullity_of_stabilization hz he c hc
  have hl := innerRank_le_fromRows_left B (0 : Matrix (Fin d) (Fin p) R)
  have hm : innerRank A ≤ innerRank Z := by rw [ha]; exact innerRank_mul_le_right _ _
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hn
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  omega

end B0192
