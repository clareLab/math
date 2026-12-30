module

public import B0194.Rank.TriangularExtension
public import B0194.Rank.HughesMaximality

@[expose] public noncomputable section

namespace B0194

open SylvesterRank

variable {R S D I J : Type*} [Ring R] [Ring S] [DivisionRing D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
  (φ : R →+* D) (hc : Subfield.closure (Set.range φ) = ⊤)
  (hm : IsMaximalRank (fun m n (A : Mat R m n) => (rowRank (A.map φ) : ℝ)))

include hc hm in
theorem existsUnique_matrix_derivation (p : SylvesterRank S)
    (hz : ∀ n (A : Mat S n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat S n n), p.rank A = n → IsUnit A)
    (f : D →+* Matrix I I S) (g : D →+* Matrix J J S) (d : R →+ Matrix I J S)
    (h : ∀ x y, d (x * y) = f (φ x) * d y + d x * g (φ y)) :
    ∃! e : D →+ Matrix I J S, (∀ x y, e (x * y) = f x * e y + e x * g y) ∧
      ∀ r, e (φ r) = d r := by
  let ψ := triangularRepresentation (f.comp φ) (g.comp φ) d h
  let q := p.amplification (I ⊕ J)
  have he := hm (q.comap ψ) (fun _ _ => le_triangular_rank p φ f g d h)
  exact existsUnique_derivation_of_triangular φ f g d h hc
    (divisionRank_extension φ ψ hc q (p.amplification_faithful hz)
      (p.amplification_isUnit hu) he)

theorem IsHughesFree.existsUnique_matrix_derivation
    {E G F : Type*} [DivisionRing E] [Group G] [DivisionRing F]
    {ψ : MonoidAlgebra E G →+* D} (hf : IsHughesFree E G D ψ) (hl : LocallyIndicable G)
    (f : D →+* Matrix I I F) (g : D →+* Matrix J J F) (d : MonoidAlgebra E G →+ Matrix I J F)
    (h : ∀ x y, d (x * y) = f (ψ x) * d y + d x * g (ψ y)) :
    ∃! e : D →+ Matrix I J F, (∀ x y, e (x * y) = f x * e y + e x * g y) ∧
      ∀ r, e (ψ r) = d r :=
  B0194.existsUnique_matrix_derivation ψ hf.2.1 (hf.isMaximalRank hl)
    (divisionRank F) (divisionRank_faithful F) (divisionRank_isUnit F) f g d h

end B0194
