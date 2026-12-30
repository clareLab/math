module

public import B0192.Coproduct.Elimination
public import B0192.Coproduct.Injectivity

@[expose] public section

namespace B0192

universe u

open Matrix

variable {E A B R : Type u} [DivisionRing E] [DivisionRing A] [DivisionRing B] [Ring R]
  {m n p : ℕ}

theorem satisfiesNullity_of_left_kernel (f : E →+* A) (g : E →+* B)
    (l : A →+* R) (r : B →+* R) (he : l.comp f = r.comp g)
    (P : Matrix (Fin m) (Fin n) A) (Q : Matrix (Fin p) (Fin n) B)
    (hp : ¬∀ c : Fin n → E, (∀ a, ∑ j, P a j * f (c j) = 0) → ∀ j, c j = 0)
    (ih : ∀ k < n, ∀ (t : ℕ) (X : Matrix (Fin m) (Fin k) A) (Y : Matrix (Fin t) (Fin k) B),
      SatisfiesNullity (fromRows (X.map l) (Y.map r))) :
    SatisfiesNullity (fromRows (P.map l) (Q.map r)) := by
  classical
  push Not at hp
  obtain ⟨x, hx, a, ha⟩ := hp
  let b : Matrix (Fin n) Unit E := Matrix.of fun j _ => x j
  have hb : b ≠ 0 := fun h => ha (congrArg (fun M => M a ()) h)
  have hz : P * b.map f = 0 := by ext i j; exact hx i
  obtain ⟨k, W, T, c, hk, hw, _, _, _⟩ := exists_column_complement b hb
  let e := l.comp f
  have heq : W.map e * T.map e + b.map e * c.map e = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    have hh := congrArg (fun M => e (M i j)) hw
    simpa [Matrix.one_apply, Matrix.mul_apply, apply_ite] using hh
  rw [Fintype.card_fin] at hk
  apply satisfiesNullity_of_column_complement _ _ _ _ _ heq (by simp [hk])
  have hl {α : Type} (V : Matrix (Fin n) α E) :
      P.map l * V.map e = (P * V.map f).map l := Matrix.map_mul.symm
  have hr {α : Type} (V : Matrix (Fin n) α E) :
      Q.map r * V.map e = (Q * V.map g).map r := by
    unfold e
    rw [he, Matrix.map_mul]
    rfl
  rw [fromRows_mul, fromRows_mul, hl, hr, hl, hr, hz, Matrix.map_zero _ (map_zero _)]
  exact satisfiesNullity_of_right_column r _ _ _ (fun t Y => ih k (by omega) t _ Y)

namespace AmalgamatedProduct

theorem satisfiesNullity_fromRows (f : E →+* A) (g : E →+* B)
    (P : Matrix (Fin m) (Fin n) A) (Q : Matrix (Fin p) (Fin n) B) :
    SatisfiesNullity (fromRows (P.map (inl f g)) (Q.map (inr f g))) := by
  classical
  induction n using Nat.strong_induction_on generalizing m p with
  | ind n ih =>
    by_cases hp : ∀ c : Fin n → E, (∀ a, ∑ j, P a j * f (c j) = 0) → ∀ j, c j = 0
    · by_cases hq : ∀ c : Fin n → E, (∀ b, ∑ j, Q b j * g (c j) = 0) → ∀ j, c j = 0
      · exact satisfiesNullity_of_independent hp hq
      · exact (satisfiesNullity_of_left_kernel g f _ _ (inl_comp_eq f g).symm Q P hq
          (fun k hk _ X Y => (ih k hk Y X).swap)).swap
    · exact satisfiesNullity_of_left_kernel f g _ _ (inl_comp_eq f g) P Q hp
        (fun k hk _ X Y => ih k hk X Y)

end AmalgamatedProduct

end B0192
