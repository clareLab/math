module

public import B0194.Rank.CoefficientModel
public import B0194.Rank.IndicableRank

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

variable {G k K D I C : Type*} [Group G] [Field k] [Field K] [DivisionRing D] [Group C]
  (φ : MonoidAlgebra k G →+* D) {N : ℕ} (σ : K →+ Mat k N N)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ) (b : Multiplicative ℤ →* C)
  (T : Finset H) {m n l s : ℕ} (A : H → Mat K m n) (e : Fin l ≃ Fin m × C)
  (f : Fin s ≃ Fin n × C)

def coefficientMatrix (g : H) : Matrix (Fin m × Fin N) (Fin n × Fin N) k :=
  fun i j => σ (A g i.1 j.1) i.2 j.2

theorem coefficientExpansion_subgroupSum :
    (coefficientExpansion σ (subgroupSum T A)).map φ =
      characterMatrix φ id T (coefficientMatrix σ A) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, coefficientExpansion, subgroupSum, map_sum, Matrix.sum_apply,
    coefficientBlock_single, characterMatrix, coefficientMatrix, id_eq]

theorem coefficientExpansion_cyclicExpansion :
    (coefficientExpansion σ (cyclicExpansion χ b T A e f)).map φ =
      (cyclicMatrix φ χ id T (coefficientMatrix σ A) b).submatrix
        (exchangeFactors e) (exchangeFactors f) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, coefficientExpansion, cyclicExpansion, map_sum, Matrix.sum_apply,
    Matrix.submatrix_apply, cyclicMatrix, id_eq]
  refine Finset.sum_congr rfl fun g _ => ?_
  change _ = if b (χ g) * (f j.1).2 = (e i.1).2 then
    φ (single g.val (σ (A g (e i.1).1 (f j.1).1) i.2 j.2)) else 0
  split
  · rw [coefficientBlock_single]
    rfl
  · rw [map_zero, Matrix.zero_apply, map_zero]

variable {d : I → ℕ} {ω : Ultrafilter I} [∀ i, Nonempty (Fin (d i))]
  {t : ∀ i, K →+ Mat k (d i) (d i)}

theorem cyclicInvariant_coefficientRank (hs : IsFieldModel ω d t)
    (hf : IsHughesFree k G D φ) (hg : H.FG) (hc : Function.Surjective χ) :
    CyclicInvariant (coefficientRank φ hs) χ := by
  intro B _ _ u S a c M x y p q
  refine tendsto_nhds_unique (tendsto_coefficientRank φ hs (cyclicExpansion χ u S M p q)) ?_
  refine ((tendsto_coefficientRank φ hs (subgroupSum S M)).const_mul
    (Fintype.card B : ℝ)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [coefficientExpansion_cyclicExpansion, rowRank_submatrix_equiv,
    rowRank_cyclicMatrix φ χ id S _ u hf hg hc, coefficientExpansion_subgroupSum,
    Nat.cast_mul, mul_div_assoc]

theorem coefficientRank_eq (hs : IsFieldModel ω d t) (hf : IsHughesFree k G D φ)
    (hl : LocallyIndicable G) {F : Type*} [DivisionRing F] (ψ : MonoidAlgebra K G →+* F)
    (hf' : IsHughesFree K G F ψ) (M : Mat (MonoidAlgebra K G) m n) :
    (coefficientRank φ hs).rank M = rowRank (M.map ψ) := by
  let Q := fun i => Fin (d i)
  have he := rank_eq_of_common_cyclicInvariant (RankUltraproduct.rank ω D Q)
    (divisionRank F) (coefficientHom φ hs) ψ
    (fun _ A => (RankUltraproduct.faithful ω D Q A).mp)
    (fun _ A => (RankUltraproduct.isUnit_iff ω D Q A).mpr)
    (divisionRank_faithful F) (divisionRank_isUnit F)
    (fun J hn hg => by
      obtain ⟨η, hp⟩ := hl J hn hg
      exact ⟨η, hp, cyclicInvariant_coefficientRank φ η hs hf hg hp,
        hf'.cyclicInvariant ψ η hg hp⟩) M
  rw [SylvesterRank.rank_eq_rowRank] at he
  exact he

end B0194
