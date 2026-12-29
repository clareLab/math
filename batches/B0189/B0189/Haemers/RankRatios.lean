module

public import B0189.Haemers.PencilDegeneration

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.LinearPencil B0189.Pencil

variable {G : Graph} {n m : ℕ} {R : Type} [Ring R]

def toRank (ρ : SylvesterRankFunction R) : SylvesterMatrixRank R where
  rank := ρ.toFun _ _
  zero := ρ.map_zero
  one := ρ.map_one
  left := ρ.mul_le_left
  right := ρ.mul_le_right
  add := ρ.map_blockDiagonal
  triangular := ρ.le_blockTriangular

def ofRank (ρ : SylvesterMatrixRank R) : SylvesterRankFunction R where
  toFun _ _ := ρ.rank
  map_zero := ρ.zero
  map_one := ρ.one
  mul_le_left := ρ.left
  mul_le_right := ρ.right
  map_blockDiagonal := ρ.add
  le_blockTriangular := ρ.triangular

theorem rank_nonneg (ρ : SylvesterMatrixRank R) (A : Matrix (Fin n) (Fin m) R) :
    0 ≤ ρ.rank A := by
  have h := rankOf_nonneg (ofRank ρ) A
  rw [rankOf_fin] at h
  exact h

theorem rank_bound [Algebra ℂ R] (ρ : SylvesterMatrixRank R)
    {M : Matrix (Fin G.n) (Fin G.n) R} {a : R}
    (he : ∀ i, M i i = a) (hz : ∀ i j, ¬ G.rel i j → M i j = 0)
    (hd : Degenerates (copies n (source G)) (copies m (target G))) :
    m * ρ.rank (Matrix.of fun _ _ : Fin 1 => a) ≤ n * ρ.rank M := by
  obtain ⟨x, hM, ha⟩ := exists_evaluation he hz
  have h := rankOf_ev_le_of_degenerates (ofRank ρ) x hd
  rw [ev_copies, ev_copies, rankOf_blockDiagonal, rankOf_blockDiagonal, rankOf_fin,
    rankOf_fin, hM, ha] at h
  exact h

def ratios (G : Graph) : Set ℝ :=
  {x : ℝ | x = 0 ∨ ∃ n m h : ℕ, 0 < n ∧ 0 < m ∧ h ∈ (Set.univ : Set ℕ) ∧
    IsFittingPencilDegeneration G n m h ∧ x = (m : ℝ) / n}

theorem upper_bound {s : Prop} {x : ℝ} (hx : x ∈ fittingRankRatios G s) :
    x ∈ upperBounds (ratios G) := by
  obtain ⟨R, _, _, ρ, M, a, he, hz, _, hp, rfl⟩ := hx
  rintro _ (rfl | ⟨n, m, h, hn, _, _, hd, rfl⟩)
  · exact div_nonneg (rank_nonneg ρ M) hp.le
  · rw [div_le_div_iff₀ (by positivity) hp, mul_comm (ρ.rank M)]
    exact rank_bound ρ he hz (degenerates hd)

theorem order_mem (G : Graph) : (G.n : ℝ) ∈ fittingRankRatios G False := by
  refine ⟨ℂ, inferInstance, inferInstance, toRank complexRank, 1, 1, fun i => ?_,
    fun i j hij => ?_, fun h => h.elim, ?_, ?_⟩
  · simp
  · exact Matrix.one_apply_ne (fun h => hij (h ▸ G.refl i))
  · have h : (Matrix.of fun _ _ : Fin 1 => (1 : ℂ)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Subsingleton.elim i j]
    rw [h, SylvesterMatrixRank.one]
    exact one_pos
  · have h : (Matrix.of fun _ _ : Fin 1 => (1 : ℂ)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Subsingleton.elim i j]
    rw [h, SylvesterMatrixRank.one, div_one]
    change (G.n : ℝ) = ((1 : Matrix (Fin G.n) (Fin G.n) ℂ).rank : ℝ)
    rw [Matrix.rank_one, Fintype.card_fin]

theorem rate_le {s : Prop} {x : ℝ} (hx : x ∈ fittingRankRatios G s) :
    fittingRate G Set.univ ≤ x :=
  csSup_le (show (ratios G).Nonempty from ⟨0, Or.inl rfl⟩) (fun _ hy => upper_bound hx hy)

end B0189.FittingPencil

end
