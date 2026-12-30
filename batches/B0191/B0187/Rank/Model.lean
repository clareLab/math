module

public import B0187.Rank.UltraproductComparison

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {k A : Type*} [Field k] [Ring A] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

omit [Ring A] in
theorem ultraRank_le_of_negligible (hn : ∀ i, 0 < n i) {θ ψ : A → MatrixSequence k n}
    (h : ∀ x, IsNegligible ω (θ x - ψ x)) {a b : ℕ} (X : Matrix (Fin a) (Fin b) A) :
    ultraRank ω θ a b X ≤ ultraRank ω ψ a b X := by
  have he := tendsto_rank_blockMatrix (fun s t => θ (X s t) - ψ (X s t))
    (fun s t => h (X s t))
  have ht := (tendsto_ultraRank (ω := ω) (θ := ψ) hn X).add he
  rw [add_zero] at ht
  refine le_of_tendsto_of_tendsto' (tendsto_ultraRank hn X) ht fun i => ?_
  simp only [normalizedRank, ← add_div]
  exact div_le_div_of_nonneg_right
    (rank_le_rank_add_rank_sub_real (expandMatrix θ X i) (expandMatrix ψ X i)) (Nat.cast_nonneg _)

theorem comap_quotientRank (hn : ∀ i, 0 < n i) (θ : A → MatrixSequence k n)
    (f : A →+* RankUltraproduct k n ω) (hf : ∀ x, f x = projection k n ω (θ x)) :
    RankFunction.comap f (quotientRank k n ω) = ultraRank ω θ := by
  have he (x : A) : IsNegligible ω (representative (f x) - θ x) := by
    rw [← projection_eq_zero_iff, map_sub, projection_representative, hf, sub_self]
  funext a b X
  change ultraRank ω (representative ∘ f) a b X = _
  exact le_antisymm (ultraRank_le_of_negligible hn he X)
    (ultraRank_le_of_negligible hn (fun x => (he x).neg.congr fun i => neg_sub _ _) X)

theorem injective_of_comap_eq {R : Type*} [Ring R] {r : RankFunction A}
    {t : RankFunction R} (ht : IsSylvesterRank t) (hf : r.IsFaithful)
    (f : A →+* R) (he : RankFunction.comap f t = r) : Function.Injective f := by
  intro x y h
  apply sub_eq_zero.mp
  apply hf
  rw [← he, RankFunction.comap]
  have hz : (Matrix.of (fun _ _ => x - y) : Matrix (Fin 1) (Fin 1) A).map f = 0 := by
    ext
    simp [h]
  rw [hz, ht.zero]

end

end B0187
