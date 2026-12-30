module

public import B0192.Descent.Diagonal
public import B0192.Descent.ConjugateRepresentation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
  {B : DivRep (X.sub N)} {s : G ⧸ N → G}

theorem exists_matrix_representation_of_conjugation (hs : ∀ a, (s a : G ⧸ N) = a)
    (θ : G ⧸ N → B.D →+* B.D)
    (hθ : ∀ a x, θ a (B.map x) = B.map (X.conjugation N (s a) x)) :
    ∃ (f : X.R →+* Matrix (G ⧸ N) (G ⧸ N) B.D)
      (e : B.D →+* Matrix (G ⧸ N) (G ⧸ N) B.D),
      (∀ x : X.sub N, e (B.map x) = f x.val) ∧
        ∀ c : G ⧸ N → B.D, ∑ a, e (c a) * f (X.unit (s a)) = 0 → ∀ a, c a = 0 := by
  let f := B.map.mapMatrix.comp (X.regularRepresentation hs)
  let e := (diagonalRingHom (G ⧸ N) B.D).comp (RingHom.pi θ)
  refine ⟨f, e, ?_, ?_⟩
  · intro x
    ext a b
    change diagonal (fun k => θ k (B.map x)) a b =
      B.map (X.regularRepresentation hs x a b)
    rw [diagonal_apply, hθ, X.regularRepresentation_sub hs]
    split <;> simp
  intro c hc a
  have hh := congrArg (fun M : Matrix (G ⧸ N) (G ⧸ N) B.D => M 1 a) hc
  change (∑ k, e (c k) * f (X.unit (s k))) 1 a = 0 at hh
  rw [Matrix.sum_apply, Finset.sum_eq_single a] at hh
  · change (diagonal (fun k => θ k (c a)) * f (X.unit (s a))) 1 a = 0 at hh
    rw [Matrix.diagonal_mul] at hh
    have hn : f (X.unit (s a)) 1 a ≠ 0 := by
      have hm : s 1 ∈ N := by rw [← QuotientGroup.eq_one_iff, hs]
      let u := X.restrictUnit N ⟨s 1, hm⟩
      have he : X.regularRepresentation hs (X.unit (s a)) 1 a = (u : X.sub N) :=
        Subtype.ext ((X.regularRepresentation_unit hs a a).trans (ite_eq_left rfl))
      change B.map (X.regularRepresentation hs (X.unit (s a)) 1 a) ≠ 0
      rw [he]
      exact (u.isUnit.map B.map).ne_zero
    exact (θ 1).injective (((mul_eq_zero.mp hh).resolve_right hn).trans (map_zero _).symm)
  · intro b _ hba
    change (diagonal (fun k => θ k (c b)) * f (X.unit (s b))) 1 a = 0
    rw [Matrix.diagonal_mul]
    have hz : X.regularRepresentation hs (X.unit (s b)) 1 a = 0 :=
      Subtype.ext ((X.regularRepresentation_unit hs b a).trans (ite_eq_right hba))
    change _ * B.map (X.regularRepresentation hs (X.unit (s b)) 1 a) = 0
    rw [hz, map_zero, mul_zero]
  · simp

theorem exists_matrix_representation (hs : ∀ a, (s a : G ⧸ N) = a)
    (hB : X.IsHughesFree N B) :
    ∃ (f : X.R →+* Matrix (G ⧸ N) (G ⧸ N) B.D)
      (e : B.D →+* Matrix (G ⧸ N) (G ⧸ N) B.D),
      (∀ x : X.sub N, e (B.map x) = f x.val) ∧
        ∀ c : G ⧸ N → B.D, ∑ a, e (c a) * f (X.unit (s a)) = 0 → ∀ a, c a = 0 := by
  choose θ hθ using fun a => X.exists_conjugation hB (s a)
  exact X.exists_matrix_representation_of_conjugation hs θ hθ

end B0192.CrossedProduct
