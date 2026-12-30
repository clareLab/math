module

public import B0192.Coproduct.Derivation
public import B0192.Sylvester.Kernel

@[expose] public section

namespace B0192.AmalgamatedProduct

universe u

open Matrix

variable {E A B : Type u} [Ring E] [Ring A] [Ring B] {f : E →+* A} {g : E →+* B}
  {U : DivRep (AmalgamatedProduct f g)}
  {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

theorem mul_fromRows_eq_zero (hu : U.IsUniversal) (hr : IsSylvesterDomain (AmalgamatedProduct f g))
    (F : Subfield U.D) (hf : ∀ a, U.map (inl f g (f a)) ∈ F)
    (P : Matrix ι κ A) (Q : Matrix μ κ B) (X : Matrix κ Unit U.D)
    (hx : (fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map * X = 0)
    (hi : LinearIndependent F (fun j => X j ()))
    (Y : Matrix σ (ι ⊕ μ) U.D)
    (hy : Y * (fromRows (P.map (inl f g)) (Q.map (inr f g))).map U.map = 0) :
    Y * fromRows (0 : Matrix ι κ U.D) ((Q.map (inr f g)).map U.map) = 0 := by
  classical
  refine mul_eq_zero_of_variation hu hr F _ _ (1 : Matrix κ κ U.D) Y X hy hx
    (by simpa using hi) ?_
  intro l w hw
  obtain ⟨δ, hd, hl, hh⟩ := exists_derivation (l.comp U.map) w (fun a => hw ⟨_, hf a⟩)
  let d : ι ⊕ μ → Module.End ℤ U.D := Sum.elim (fun _ => 0) (fun _ => -w)
  refine ⟨δ, diagonal d, 0, hd, ?_⟩
  rw [Matrix.map_one _ (map_zero l) (map_one l), Matrix.mul_one, Matrix.mul_zero, add_zero]
  ext i j : 1
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i with
  | inl a => simp [d, hl]
  | inr b => simp [d, hh, sub_eq_add_neg]

end B0192.AmalgamatedProduct
