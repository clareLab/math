module

public import B0187.Rank.Centre
public import B0187.Rank.Embedding
public import B0187.Envelope.Realization
public import B0187.Envelope.Faithful

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {A k : Type*} [Ring A] [Field k] {β : ℕ → A}
  {S : Subring (Operator A)}
  {hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A))}
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ} {ρ : RankFunction A} {θ : A → MatrixSequence k n}

theorem isNegligible_pairedMap_scalar (hρ : IsSylvesterRank ρ)
    (ht : ∀ a b (X : Matrix (Fin a) (Fin b) A),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (ρ a b X)))
    (ha : ∀ a b, IsNegligible ω (θ (a + b) - θ a - θ b)) (x : S) (a : A)
    (hx : (x : Operator A) = scalar a) (c : ℕ → k)
    (hc : IsNegligible ω (θ a - scalarSequence n c)) :
    IsNegligible (pairedUltrafilter ω) (pairedMap S β hS θ x -
      scalarSequence (pairedSize n) (fun j => c (Nat.unpair j).2)) := by
  obtain ⟨K, hK⟩ := exists_rank_truncationHom_sub_le β (expressionOf S β hS x)
    (FreeRing.of (Sum.inr a)) (by rw [evaluation_expressionOf, hx]; simp [evaluation])
  refine isNegligible_paired ht (fun p => levelMatrix S β hS θ x p - c p.2 • 1)
    K fun m hm => ?_
  let Y := truncationHom β m (expressionOf S β hS x)
  let Z : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A := Matrix.diagonal fun _ => a
  refine ⟨Y - Z, fun s t i => θ (Y s t) i - if s = t then c i • 1 else 0,
    ?_, fun s t => ?_, fun i => ?_⟩
  · simpa [Y, Z, truncationHom] using hK m hm ρ hρ
  · have hh : IsNegligible ω fun i => θ (Z s t) i - if s = t then c i • 1 else 0 := by
      by_cases he : s = t
      · exact hc.congr fun i => by simp [Z, he, scalarSequence]
      · exact (isNegligible_zero_of_add ha).congr fun i => by simp [Z, he]
    refine ((isNegligible_sub_of_add ha (Y s t) (Z s t)).add hh).congr fun i => ?_
    simp only [Matrix.sub_apply]
    abel
  · show (expandMatrix θ Y i).submatrix _ _ - c i • 1 = _
    have he : (c i • (1 : Matrix (Fin (2 ^ m * n i)) (Fin (2 ^ m * n i)) k)) =
        (blockMatrix fun s t : Fin (2 ^ m) =>
          if s = t then c i • (1 : Matrix (Fin (n i)) (Fin (n i)) k) else 0).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      rw [← Matrix.submatrix_one_equiv finProdFinEquiv.symm, one_eq_blockMatrix]
      ext s t
      simp only [Matrix.smul_apply, Matrix.submatrix_apply, blockMatrix, Matrix.of_apply]
      split <;> simp [-finProdFinEquiv_symm_apply]
    rw [he]
    rfl

end

end B0187
