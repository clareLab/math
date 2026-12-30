module

public import B0194.Rank.UnitaryModels

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open Matrix hiding single
open scoped Classical InnerProductSpace

variable {G Q I : Type*} [Group G] [Group Q] {q : G →* Q}
  {ω : Ultrafilter I} {d : I → ℕ} {σ : ∀ i, G → Mat ℂ (d i) (d i)}
  {m n N : ℕ}

theorem modelMatrix_apply (ρ : G → Mat ℂ N N) (A : Mat (MonoidAlgebra ℂ G) m n)
    (j : Fin m) (k : Fin n) (a b : Fin N) :
    modelMatrix ρ A (j, a) (k, b) = modelSum ρ (A j k) a b := by
  rw [← modelExpansion_augmentation]
  rfl

theorem trace_modelMatrix (ρ : G → Mat ℂ N N) (A : Mat (MonoidAlgebra ℂ G) m m) :
    (modelMatrix ρ A).trace = ∑ j, (modelSum ρ (A j j)).trace := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, modelMatrix_apply]

theorem trace_gram_modelMatrix (ρ : G → Mat ℂ N N) (A : Mat (MonoidAlgebra ℂ G) m n) :
    ((modelMatrix ρ A)ᴴ * modelMatrix ρ A).trace =
      ∑ k, ∑ j, ((modelSum ρ (A j k))ᴴ * modelSum ρ (A j k)).trace := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, Matrix.mul_apply, conjTranspose_apply,
    modelMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

local instance (l : ℕ) : DecidableEq (Fin l) := fun _ _ => Classical.propDecidable _

theorem UnitaryModel.trace_column (h : UnitaryModel q ω d σ) (j : Fin m)
    (y : Fin m → MonoidAlgebra ℂ G) :
    Tendsto (fun i => (modelSum (σ i) (y j)).trace / (d i : ℂ)) ω
      (𝓝 ⟪lp.single 2 (j, (1 : Q)) 1, markedColumn q y⟫_ℂ) := by
  have ht := h.trace_inner j (single 1 1) y
  simpa only [markedColumn_single, map_one, modelSum_single, one_smul, h.model.2.1,
    conjTranspose_one, Matrix.one_mul] using ht

theorem UnitaryModel.norm_column (h : UnitaryModel q ω d σ) (y : Fin m → MonoidAlgebra ℂ G) :
    Tendsto (fun i => (∑ j, ((modelSum (σ i) (y j))ᴴ *
      modelSum (σ i) (y j)).trace) / (d i : ℂ)) ω
      (𝓝 ⟪markedColumn q y, markedColumn q y⟫_ℂ) := by
  have he : ∑ j, markedColumn q (Pi.single j (y j)) = markedColumn q y := by
    have hs (s : Finset (Fin m)) :
        ∑ j ∈ s, markedColumn q (Pi.single j (y j)) =
          markedColumn q (∑ j ∈ s, Pi.single j (y j)) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, markedColumn_zero]
      | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, markedColumn_add]
    rw [hs, show ∑ j, Pi.single j (y j) = y by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]]
  have ht := tendsto_finsetSum Finset.univ fun j _ => h.trace_inner j (y j) y
  simpa only [← Finset.sum_div, ← sum_inner, he] using ht

theorem UnitaryModel.projection_bound (h : UnitaryModel q ω d σ)
    (A : Mat (MonoidAlgebra ℂ G) m m) {L : ℝ}
    (ht : Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / d i) ω (𝓝 L)) :
    ∑ j, projectionForm (lp.single 2 (j, (1 : Q)) 1) (markedColumn q (A.col j)) ≤ L := by
  have hh (j : Fin m) := (Complex.continuous_re.tendsto _).comp
    (h.trace_column j (A.col j))
  have hk (j : Fin m) := (Complex.continuous_re.tendsto _).comp
    (h.norm_column (A.col j))
  have hp := tendsto_finsetSum Finset.univ fun j _ => ((hh j).const_mul 2).sub (hk j)
  simp only [Function.comp_def, Complex.div_natCast_re,
    show ∀ v : L2 (Fin m × Q), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from
      fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v] at hp
  refine le_of_tendsto_of_tendsto' hp ht fun i => ?_
  have hb := div_le_div_of_nonneg_right (trace_rank_bound (modelMatrix (σ i) A))
    (Nat.cast_nonneg (α := ℝ) (d i))
  rw [trace_modelMatrix, trace_gram_modelMatrix, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div] at hb
  simpa only [col, transpose_apply, sub_div, mul_div_assoc] using hb

theorem UnitaryModel.exists_rank (h : UnitaryModel q ω d σ) (hq : Function.Surjective q) :
    ∃ r : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
        vnRank (A.map (mapDomain q)) ≤ r.rank A) ∧
      ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
        Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / d i) ω (𝓝 (r.rank A)) := by
  obtain ⟨r, hr⟩ := h.model.exists_rank
  refine ⟨r, ?_, hr⟩
  intro m n A
  rw [vnRank_eq_sum_markedRankTerm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (m + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  choose x hx using fun j => exists_markedColumn_lt hq A j
    (sub_lt_self (markedRankTerm q A j) hd)
  let B : Mat (MonoidAlgebra ℂ G) n m := fun a b => x b a
  have he : ∑ j, (markedRankTerm q A j - δ) ≤ r.rank A := by
    refine le_trans ?_ ((h.projection_bound (A * B) (hr _ _ _)).trans (r.rank_mul_le_left A B))
    exact Finset.sum_le_sum fun j _ => (hx j).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at he
  have hm : δ * (m + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end B0194
