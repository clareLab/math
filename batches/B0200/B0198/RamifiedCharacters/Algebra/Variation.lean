module

public import B0198.RamifiedCharacters.Algebra.Defect

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

variable {L : AddSubgroup V} {e h : Coefficients V}

theorem correction_sub (hL : Isotropic q L) (i : Bits) (y : Coefficients V)
    (hh : Defect L h) :
    correction q i (y - h) - correction q i y =
      bit i.a * (q.B y.1 h.2.1 + q.B y.2.1 h.1) := by
  rcases hh with ⟨hf, hv, hz, _, ef, ev, ez⟩
  have h₁ := q.double_right ez y.2.2.1
  have h₂ := q.double_right ev y.2.1
  have h₃ := q.double_right ez y.2.1
  have h₄ := q.double_left ev y.2.2.1
  have h₅ := q.double_right ez y.1
  have h₆ := q.double_left ef y.2.2.1
  simp [correction, sub_eq_add_neg, q.add, q.add_right, q.neg_left, q.neg_right,
    q.polar, q.quadratic_neg, hL _ hv, hL _ hz, q.orthogonal hL hv hz,
    q.orthogonal hL hf hv, q.orthogonal hL hf hz, q.symm h.1 y.2.1]
  grind

theorem pair_translate (i : Bits) (y : Coefficients V) (hh : Defect L h) :
    pair q (translate i y) (translate i h) - pair q y h =
      bit i.a * (q.B y.1 h.2.1 + q.B y.2.1 h.1) := by
  rcases hh with ⟨_, _, _, _, ef, ev, _⟩
  have h₁ := q.double_right ef y.2.2.2
  have h₂ := q.double_right ef y.2.2.1
  have h₃ := q.double_right ef y.2.1
  have h₄ := q.double_right ef y.1
  have h₅ := q.double_right ev y.2.2.1
  have h₆ := q.double_right ev y.1
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [pair, translate, bit, sub_eq_add_neg, q.add, q.add_right, q.neg_left,
      q.neg_right] <;> grind

theorem central_sub (hL : Isotropic q L) (i j : Bits) (x y : Coefficients V)
    (α : R) (he : Defect L e) (hh : Defect L h) :
    2 * central q i j (x - e) (y - h) α = 2 * central q i j x y α := by
  rcases he with ⟨ef, _, _, _, de, _, _⟩
  rcases hh with ⟨hf, hv, _, _, df, dv, _⟩
  have h₁ := q.double_right de x.1
  have h₂ := q.double_right df y.1
  have h₃ := q.double_left de y.2.1
  have h₄ := q.double_left de y.1
  have h₅ := q.double_right dv x.1
  have h₆ := q.double_right df x.1
  simp [central, sub_eq_add_neg, q.polar, q.quadratic_neg, hL _ ef, hL _ hf, q.add,
    q.add_right, q.neg_left, q.neg_right, q.orthogonal hL ef hf, q.orthogonal hL ef hv]
  grind

end B0198.RamifiedCharacters
