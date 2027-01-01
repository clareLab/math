module

public import B0194.Rank.DivisionWindow

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {ι κ G E : Type*} [Group G] [DivisionRing E]

theorem IsAmenable.exists_window (ha : IsAmenable G) [Fintype ι] [Fintype κ]
    (A : Matrix ι κ (MonoidAlgebra E G)) {δ : ℝ} (hd : 0 < δ) :
    ∃ S U : Finset G, S.Nonempty ∧ S ⊆ U ∧ (U.card : ℝ) ≤ (1 + δ) * S.card ∧
      ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, g⁻¹ * x ∈ U := by
  let T := Finset.univ.biUnion fun p : ι × κ => (A p.1 p.2).coeff.support.image Inv.inv
  let η := δ / (T.card + 1)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨S, hn, hs⟩ := ha T η he
  let B := fun g : G => symmDiff (S.image (g * ·)) S
  let U := S ∪ T.biUnion B
  have hl : ((T.biUnion B).card : ℝ) ≤ ∑ g ∈ T, ((B g).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hb : ((T.biUnion B).card : ℝ) ≤ δ * S.card := by
    refine hl.trans ((Finset.sum_le_sum hs).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h : ((T.card : ℝ) + 1) * η = δ := by
      unfold η
      exact mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨S, U, hn, Finset.subset_union_left, ?_, ?_⟩
  · have hh : (U.card : ℝ) ≤ S.card + ((T.biUnion B).card : ℝ) := by
      exact_mod_cast Finset.card_union_le S (T.biUnion B)
    linarith
  · intro i j g hg x hx
    by_cases h : g⁻¹ * x ∈ S
    · exact Finset.mem_union.mpr (Or.inl h)
    have ht : g⁻¹ ∈ T := Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem Inv.inv hg⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨_, ht, Finset.mem_symmDiff.mpr
      (Or.inl ⟨Finset.mem_image_of_mem (g⁻¹ * ·) hx, h⟩)⟩))

theorem window_comparison {s u w a b δ : ℝ} (hs : 0 < s) (hu : u ≤ (1 + δ) * s)
    (hb : 0 ≤ b) (ha' : s * a ≤ w) (hb' : w ≤ u * b) :
    a ≤ (1 + δ) * b := by
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc, mul_comm s (1 + δ)]
  exact ha'.trans (hb'.trans (mul_le_mul_of_nonneg_right hu hb))

variable {D D' : Type*} [DivisionRing D] [DivisionRing D'] [Fintype ι] [Fintype κ]

theorem IsAmenable.rowRank_le (ha : IsAmenable G) (φ : MonoidAlgebra E G →+* D)
    (ψ : MonoidAlgebra E G →+* D') (hf : Function.Injective φ) (hg : Function.Injective ψ)
    (A : Matrix ι κ (MonoidAlgebra E G)) :
    (rowRank (A.map φ) : ℝ) ≤ rowRank (A.map ψ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let b : ℝ := rowRank (A.map ψ)
  let δ := ε / (b + 1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S, U, hn, _, hu, hs⟩ := ha.exists_window A hd
  have h := window_comparison (by exact_mod_cast hn.card_pos) hu hb
    (a := (rowRank (A.map φ) : ℝ)) (w := (rowRank (windowMatrix A S U) : ℝ))
    (by exact_mod_cast (division_window_bounds φ hf hs).1)
    (by unfold b; exact_mod_cast (division_window_bounds ψ hg hs).2)
  have he : δ * (b + 1) = ε := div_mul_cancel₀ _ (by positivity)
  change _ ≤ b + ε
  linarith

theorem IsAmenable.rowRank_eq (ha : IsAmenable G) (φ : MonoidAlgebra E G →+* D)
    (ψ : MonoidAlgebra E G →+* D') (hf : Function.Injective φ) (hg : Function.Injective ψ)
    (A : Matrix ι κ (MonoidAlgebra E G)) :
    rowRank (A.map φ) = rowRank (A.map ψ) := by
  exact_mod_cast le_antisymm (ha.rowRank_le φ ψ hf hg A) (ha.rowRank_le ψ φ hg hf A)

end B0194
