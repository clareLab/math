module

public import B0187.Groups.ProjectiveMetric

@[expose] public section

namespace B0187

noncomputable section

open Statements
open scoped commutatorElement

variable {k R G : Type*} [Field k] [Ring R] [Group G] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem exists_projective_metric (f : R →+* RankUltraproduct k n ω) (hn : ∀ i, 0 < n i)
    (hf : Function.Injective f) (hc : ∀ z ∈ Set.center R, f z ∈ Set.center _)
    (ι : G →* Rˣ) (hi : Function.Injective ι) (h : ∀ g, ∃ a b : Rˣ, ⁅a, b⁆ = ι g)
    (d : G → G → ℝ)
    (hd : ∀ g g', entryRank (quotientRank k n ω) (f (ι g).val - f (ι g').val) = d g g') :
    ∃ (e : ProjectiveElementaryGroup R → ProjectiveElementaryGroup R → ℝ)
      (j : G →* ProjectiveElementaryGroup R), IsRankMetric k _ e ∧ Function.Injective j ∧
        ∀ g g', 8 / 25 * d g g' ≤ e (j g) (j g') ∧ e (j g) (j g') ≤ 2 / 5 * d g g' := by
  obtain ⟨π, hπ, he⟩ := exists_projective_representation f hn hf hc
  have hn' (i : ℕ) : 0 < fiveSize n i := Nat.mul_pos (by decide) (hn i)
  let j := (projectiveMap R).comp (elementaryDiagonal ι h)
  refine ⟨unitMetric π, j, isRankMetric_of_unit_hom
    (fun i => Nat.mul_pos (hn' i) (hn' i)) π hπ, projective_diagonal_injective ι hi h, ?_⟩
  let u := (Units.map f.toMonoidHom).comp ι
  have hu (g : G) : (π (j g)).val =
      tensorOperator (fiveEmbedding (u g).val) (fiveEmbedding ((u g)⁻¹).val) := by
    have hu₁ : (blockUnitHom f (elementaryDiagonal ι h g)).val = fiveEmbedding (u g).val :=
      blockUnitHom_diagonal f ι h g
    have hu₂ : ((blockUnitHom f (elementaryDiagonal ι h g))⁻¹).val =
        fiveEmbedding ((u g)⁻¹).val := by
      rw [← map_inv, ← map_inv, ← map_inv u]
      exact blockUnitHom_diagonal f ι h g⁻¹
    rw [show j g = projectiveMap R (elementaryDiagonal ι h g) from rfl, he, ← hu₁, ← hu₂]
    rfl
  intro g g'
  have hh := entryRank_diagonal_bounds hn (u g).val ((u g)⁻¹).val (u g').val ((u g')⁻¹).val
  have hgg : entryRank (quotientRank k n ω) ((u g).val - (u g').val) = d g g' := hd g g'
  dsimp only at hh
  rw [entryRank_inv_sub_inv (isSylvesterRank_quotientRank hn), hgg] at hh
  rw [unitMetric, hu, hu]
  constructor <;> linarith [hh.1, hh.2]

end

end B0187
