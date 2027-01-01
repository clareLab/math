module

public import B0194.Rank.ExtremalCoefficient
public import B0194.Rank.RankCongruence

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v

variable {E : Type v} [DivisionRing E] {G I : Type u} [Group G]

theorem one_le_rowRank_scalar {x : E} (hx : x ≠ 0) :
    1 ≤ rowRank (Matrix.of fun (_ _ : Fin 1) => x) := by
  let A := Matrix.of fun (_ _ : Fin 1) => x
  let B := Matrix.of fun (_ _ : Fin 1) => x⁻¹
  have he : A * B = 1 := by
    ext i j
    simp [A, B, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, hx]
  have hl := (rowRank_mul_le A B).1
  rwa [he, rowRank_one, Fintype.card_fin] at hl

namespace FiniteQuotientFamily

variable (P : FiniteQuotientFamily G I) {ω : Ultrafilter I}

theorem scalarRank_limit_eq_one (h : P.Growing ω) (s : SylvesterRank (MonoidAlgebra E G))
    (hs : ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (s.rank A)))
    (x : MonoidAlgebra E G) (hx : x ≠ 0) : s.scalarRank x = 1 := by
  let a := fun g => Matrix.of fun (_ _ : Fin 1) => x.coeff g
  have ht : x.coeff.support.Nonempty := by
    by_contra ht
    have hz := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp ht)
    exact hx (by ext g; simp [hz])
  obtain ⟨g, hg, he⟩ := P.exists_coefficient_le h _ ht
  have ha : groupMatrix a x.coeff.support = Matrix.of fun (_ _ : Fin 1) => x := by
    refine Matrix.ext fun i j => ?_
    exact sum_coeff_single x
  have hu := s.rank_le_width (Matrix.of fun (_ _ : Fin 1) => x)
  rw [Nat.cast_one] at hu
  refine le_antisymm hu ?_
  have hl := he E s hs 1 1 a
  rw [ha] at hl
  exact le_trans (by exact_mod_cast one_le_rowRank_scalar (Finsupp.mem_support_iff.mp hg)) hl

theorem scalar_limit {l : Filter I} (h : P.Growing l) (x : MonoidAlgebra E G) (hx : x ≠ 0) :
    Tendsto (fun i => regularRank
      (Matrix.of fun (_ _ : Fin 1) => mapDomain (P.π i) x)) l (𝓝 1) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have hw : P.Growing ω := fun H hn hg => (h H hn hg).mono_left hω
  obtain ⟨s, hs⟩ := P.exists_rank_limit ω E
  have ht := hs 1 1 (Matrix.of fun (_ _ : Fin 1) => x)
  rw [← P.scalarRank_limit_eq_one hw s hs x hx]
  exact ht

end FiniteQuotientFamily

end B0194
