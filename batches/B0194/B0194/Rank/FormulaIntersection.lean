module

public import B0194.Rank.DoubleCost

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u v

variable {R : Type u} [Ring R] {T : Type v} [Ring T]
  {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

def stack (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix α κ R) (D : Matrix α β R) :=
  fromCols (fromRows A C) (fromBlocks B 0 0 D)

theorem length_intersection (p : SylvesterRank R) (A : Matrix ι κ R) (B : Matrix ι μ R)
    (C : Matrix α κ R) (D : Matrix α β R) :
    length p (system A B ⊓ system C D) =
      Fintype.card κ - p.rankOf (stack A B C D) + (p.rankOf B + p.rankOf D) := by
  rw [system_inf, length_system, SylvesterRank.ppLength, p.rankOf_fromBlocks_diagonal]
  rfl

theorem length_map (f : R →+* T) (p : SylvesterRank R) (q : SylvesterRank T)
    (h : ∀ m n (A : Mat R m n), q.rank (A.map f) = p.rank A)
    (A : Matrix ι κ R) (B : Matrix ι μ R) :
    length q (system (A.map f) (B.map f)) = length p (system A B) := by
  have hr {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b R) :
      q.rankOf (X.map f) = p.rankOf X :=
    h _ _ (X.submatrix (Fintype.equivFin a).symm (Fintype.equivFin b).symm)
  rw [length_system, length_system, SylvesterRank.ppLength, SylvesterRank.ppLength,
    ← fromCols_map, hr, hr]

theorem length_inf_map (f : R →+* T) (p : SylvesterRank R) (q : SylvesterRank T)
    (h : ∀ m n (A : Mat R m n), q.rank (A.map f) = p.rank A)
    (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix α κ R) (D : Matrix α β R) :
    length q (system (A.map f) (B.map f) ⊓ system (C.map f) (D.map f)) =
      length p (system A B ⊓ system C D) := by
  rw [system_inf, system_inf, ← fromRows_map,
    ← show (fromBlocks B 0 0 D).map f = fromBlocks (B.map f) 0 0 (D.map f) by
      simp [fromBlocks_map, Matrix.map_zero _ (map_zero _)],
    length_map f p q h]

theorem intersection_bound (p : SylvesterRank R) {X Y W : Formula R κ}
    (hx : Definable X) (hy : Definable Y) (hw : Definable W) :
    length p (W ⊓ X) + length p (W ⊓ Y) ≤ length p W + length p (X ⊓ Y) := by
  refine (length_inf_le p (hw.inf hx) (hw.inf hy) hw inf_le_left inf_le_left).trans ?_
  exact add_le_add le_rfl (length_mono _ ((hw.inf hx).inf (hw.inf hy)) (hx.inf hy)
    (inf_le_inf inf_le_right inf_le_right))

theorem length_le_double (f g : R →+* T) (p : SylvesterRank R) (q : SylvesterRank T)
    (hf : ∀ m n (A : Mat R m n), q.rank (A.map f) = p.rank A)
    (hg : ∀ m n (A : Mat R m n), q.rank (A.map g) = p.rank A)
    (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix α κ R) (D : Matrix α β R)
    (hc : C.map f = C.map g) (hd : D.map f = D.map g) :
    2 * length p (system C D ⊓ system A B) ≤ length p (system C D) +
      length q (system (A.map f) (B.map f) ⊓ system (A.map g) (B.map g)) := by
  have h := intersection_bound q (definable_system (A.map f) (B.map f))
    (definable_system (A.map g) (B.map g)) (definable_system (C.map f) (D.map f))
  rw [length_inf_map f p q hf, length_map f p q hf, hc, hd, length_inf_map g p q hg] at h
  rwa [two_mul]

end B0194.PP
