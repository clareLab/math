module

public import B0192.Coproduct.HNNElimination
public import B0192.Coproduct.HNNInjectivity
public import B0192.Coproduct.Sylvester

@[expose] public section

namespace B0192.RingHNNExtension

universe u

open Matrix

variable {E D : Type u} [DivisionRing E] [DivisionRing D] (f g : E →+* D)

theorem satisfiesNullity_fin {m n : ℕ} (P Q : Matrix (Fin m) (Fin n) D) :
    SatisfiesNullity (incidenceMatrix f g P Q) := by
  classical
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases h : ∃ b : Matrix (Fin n) Unit E, b ≠ 0 ∧ (P * b.map f = 0 ∨ Q * b.map g = 0)
    · obtain ⟨b, hb, hz⟩ := h
      obtain ⟨k, W, T, c, hk, hw, _, _, _⟩ := exists_column_complement b hb
      let e := (of f g).comp f
      have heq : W.map e * T.map e + b.map e * c.map e = 1 := by
        rw [← Matrix.map_mul, ← Matrix.map_mul]
        ext i j
        have hh := congrArg (fun M => e (M i j)) hw
        simpa [Matrix.one_apply, Matrix.mul_apply, apply_ite] using hh
      rw [Fintype.card_fin] at hk
      apply satisfiesNullity_of_column_complement _ _ _ _ _ heq (by simp [hk])
      unfold e
      rw [incidenceMatrix_mul, incidenceMatrix_mul]
      exact satisfiesNullity_of_column f g _ _ _ _ hz (ih k (by omega) _ _)
        (fun _ _ => ih k (by omega) _ _)
    · apply satisfiesNullity_of_independent
      · intro x hx a
        by_contra hn
        let b : Matrix (Fin n) Unit E := Matrix.of fun j _ => x j
        exact h ⟨b, fun he => hn (congrArg (fun M => M a ()) he),
          Or.inl (by ext i j; exact hx i)⟩
      · intro x hx a
        by_contra hn
        let b : Matrix (Fin n) Unit E := Matrix.of fun j _ => x j
        exact h ⟨b, fun he => hn (congrArg (fun M => M a ()) he),
          Or.inr (by ext i j; exact hx i)⟩

theorem satisfiesNullity_incidenceMatrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P Q : Matrix ι κ D) : SatisfiesNullity (incidenceMatrix f g P Q) := by
  let e := (Fintype.equivFin ι).symm
  let a := (Fintype.equivFin κ).symm
  apply satisfiesNullity_of_submatrix _ e a
  exact satisfiesNullity_fin f g (P.submatrix e a) (Q.submatrix e a)

end B0192.RingHNNExtension
