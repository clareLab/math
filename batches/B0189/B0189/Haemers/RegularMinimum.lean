module

public import B0189.Haemers.RegularCorner

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0177

variable {G : Graph} {x : ℝ}

theorem regular_le_of_ratio {s : Prop} (hx : x ∈ fittingRankRatios G s) :
    ∃ y ∈ regularFittingRanks G, y ≤ x := by
  obtain ⟨R, _, _, ρ, M, a, hd, hz, _, hp, rfl⟩ := hx
  obtain ⟨U, _, _, σ, f, hu, hf, he⟩ := algebraRankRegular ℂ R (sylvesterRank ρ)
  have hr : σ.rankOf (f a) = ρ.rank (Matrix.of fun _ _ : Fin 1 => a) :=
    he (Matrix.of fun _ _ : Fin 1 => a)
  have hd' (i) : M.map f i i = f a := by rw [Matrix.map_apply, hd]
  have hz' (i j) (h : ¬ G.rel i j) : M.map f i j = 0 := by
    rw [Matrix.map_apply, hz i j h, map_zero]
  obtain ⟨y, hy, hle⟩ := regular_fit σ hu hf hd' hz' (hp.trans_eq hr.symm)
  refine ⟨y, hy, ?_⟩
  have hm : σ.rank (M.map f) = ρ.rank M := he M
  rwa [hm, hr] at hle

theorem regular_subset : regularFittingRanks G ⊆ fittingRankRatios G False := by
  rintro _ ⟨R, _, _, ρ, M, _, _, hd, hz, rfl⟩
  have h : (Matrix.of fun _ _ : Fin 1 => (1 : R)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Subsingleton.elim i j]
  exact ⟨R, inferInstance, inferInstance, ρ, M, 1, hd, hz, fun f => f.elim,
    by rw [h, ρ.one]; exact one_pos, by rw [h, ρ.one, div_one]⟩

theorem regularMinimum : RegularFittingRankMinimum := by
  intro G hg
  obtain ⟨y, hy, hle⟩ := regular_le_of_ratio (minimum G hg True).1.1
  have hl : fittingRate G Set.univ ∈ lowerBounds (regularFittingRanks G) :=
    fun _ hx => rate_le (regular_subset hx)
  exact ⟨(le_antisymm hle (hl hy)) ▸ hy, hl⟩

theorem exists_degeneration_of_regular_bound (hg : 0 < G.n) {b : ℕ}
    (h : ∀ x ∈ regularFittingRanks G, (b : ℝ) < x) :
    ∃ n m k, 0 < n ∧ b * n < m ∧ IsFittingPencilDegeneration G n m k := by
  refine exists_strict_degeneration (s := True) hg ?_
  intro x hx
  obtain ⟨y, hy, hyx⟩ := regular_le_of_ratio hx
  exact (h y hy).trans_le hyx

end B0189.FittingPencil

end
