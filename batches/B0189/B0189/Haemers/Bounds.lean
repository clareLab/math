module

public import B0189.ProjectiveRank.Basic

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module
open scoped InnerProductSpace

variable {K : Type} [Field K] {G : Graph} {t : ℕ}

theorem isFittingMatrix_one (G : Graph) (t : ℕ) :
    IsFittingMatrix (K := K) G t 1 := by
  refine ⟨fun v i j => by simp [Matrix.one_apply], fun v w h i j => ?_⟩
  have hne : v ≠ w := fun e => h (e ▸ G.refl v)
  simp [hne]

def fractionalHaemersValues (K : Type) [Field K] (G : Graph) : Set ℝ :=
  {c | ∃ t : ℕ, 0 < t ∧ ∃ M : Matrix (Fin G.n × Fin t) (Fin G.n × Fin t) K,
    IsFittingMatrix G t M ∧ c = (M.rank : ℝ) / t}

theorem fractionalHaemersValues_nonempty (K : Type) [Field K] (G : Graph) :
    (fractionalHaemersValues K G).Nonempty :=
  ⟨_, 1, one_pos, 1, isFittingMatrix_one G 1, rfl⟩

theorem fractionalHaemersValues_nonneg {c : ℝ} (hc : c ∈ fractionalHaemersValues K G) :
    0 ≤ c := by
  obtain ⟨_, _, _, _, rfl⟩ := hc
  positivity

theorem fractionalHaemersBound_nonneg (K : Type) [Field K] (G : Graph) :
    0 ≤ fractionalHaemersBound K G :=
  le_csInf (fractionalHaemersValues_nonempty K G) fun _ hx => fractionalHaemersValues_nonneg hx

theorem fractionalHaemersBound_le {M : Matrix (Fin G.n × Fin t) (Fin G.n × Fin t) K}
    (ht : 0 < t) (hM : IsFittingMatrix G t M) :
    fractionalHaemersBound K G ≤ (M.rank : ℝ) / t := by
  have hb : BddBelow (fractionalHaemersValues K G) :=
    ⟨0, fun _ hx => fractionalHaemersValues_nonneg hx⟩
  exact csInf_le hb ⟨t, ht, M, hM, rfl⟩

theorem fractionalHaemersBound_le_haemersBound (G : Graph) :
    fractionalHaemersBound ℂ G ≤ haemersBound G := by
  unfold haemersBound
  refine le_csInf ⟨_, 1, isFittingMatrix_one G 1, rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩
  simpa using fractionalHaemersBound_le one_pos hM

theorem fractionalHaemersBound_le_of_product {d : ℕ}
    (A : Matrix (Fin G.n × Fin t) (Fin d) K) (B : Matrix (Fin d) (Fin G.n × Fin t) K)
    (ht : 0 < t) (h : IsFittingMatrix G t (A * B)) :
    fractionalHaemersBound K G ≤ (d : ℝ) / t := by
  have hd : (A * B).rank ≤ d := (rank_mul_le_left A B).trans
    (A.rank_le_card_width.trans (Fintype.card_fin d).le)
  exact (fractionalHaemersBound_le ht h).trans (by gcongr)

theorem fractionalHaemersBound_le_complementProjectiveRank (G : Graph) :
    fractionalHaemersBound ℂ G ≤ complementProjectiveRank G := by
  rw [complementProjectiveRank_eq]
  refine le_csInf (projectiveValues_nonempty G.refl) ?_
  rintro _ ⟨d, r, U, hr, hU, ho, rfl⟩
  let e := fun v => (stdOrthonormalBasis ℂ (U v)).reindex (finCongr (hU v))
  let x := fun v i => ((e v i : U v) : EuclideanSpace ℂ (Fin d))
  let B : Matrix (Fin d) (Fin G.n × Fin r) ℂ := of fun k a => x a.1 a.2 k
  have he : ∀ v w i j, (Bᴴ * B) (v, i) (w, j) = ⟪x v i, x w j⟫_ℂ := by
    intro v w i j
    rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  refine fractionalHaemersBound_le_of_product Bᴴ B hr
    ⟨fun v i j => ?_, fun v w h i j => ?_⟩
  · rw [he]
    exact orthonormal_iff_ite.mp (e v).orthonormal i j
  · rw [he]
    exact (ho v w h).inner_eq (e v i).2 (e w j).2

theorem fractionalHaemersBounds : FractionalHaemersBounds :=
  fun G => ⟨fractionalHaemersBound_nonneg ℂ G, fractionalHaemersBound_le_haemersBound G,
    fractionalHaemersBound_le_complementProjectiveRank G⟩

end B0189

end
