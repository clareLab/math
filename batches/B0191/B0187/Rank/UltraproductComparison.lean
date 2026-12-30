module

public import B0187.Rank.Comparison
public import B0187.Rank.Factorization
public import B0187.Rank.Ultraproduct

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ} {a b c d : ℕ}

abbrev ExpandedSequence (k : Type*) (n : ℕ → ℕ) (a b : ℕ) :=
  (i : ℕ) → Matrix (Fin a × Fin (n i)) (Fin b × Fin (n i)) k

def blockProjection (ω : Ultrafilter ℕ) (X : ExpandedSequence k n a b) :
    Matrix (Fin a) (Fin b) (RankUltraproduct k n ω) :=
  Matrix.of fun s t => projection k n ω fun i =>
    Matrix.of fun x y => X i (s, x) (t, y)

theorem blockProjection_mul (X : ExpandedSequence k n a b) (Y : ExpandedSequence k n b c) :
    blockProjection ω (fun i => X i * Y i) = blockProjection ω X * blockProjection ω Y := by
  ext s t
  simp only [blockProjection, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  apply congrArg (projection k n ω)
  funext i
  ext x y
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem blockProjection_eq_of_eventuallyEq {X Y : ExpandedSequence k n a b}
    (h : ∀ᶠ i in ω, X i = Y i) :
    blockProjection ω X = blockProjection ω Y := by
  ext s t
  apply projection_eq_of_eventuallyEq
  filter_upwards [h] with i hi
  simp [hi]

theorem blockProjection_expandMatrix (X : Matrix (Fin a) (Fin b) (RankUltraproduct k n ω)) :
    blockProjection ω (expandMatrix representative X) = X := by
  ext s t
  exact projection_representative (X s t)

theorem isVonNeumannRegular_rankUltraproduct :
    IsVonNeumannRegular (RankUltraproduct k n ω) := by
  intro x
  choose Y hY using fun i => exists_matrix_generalized_inverse (representative x i)
  refine ⟨projection k n ω Y, ?_⟩
  have he : representative x * Y * representative x = representative x := funext hY
  simpa using congrArg (projection k n ω) he

def quotientRank (k : Type*) [Field k] (n : ℕ → ℕ) (ω : Ultrafilter ℕ) :
    RankFunction (RankUltraproduct k n ω) :=
  ultraRank ω representative

theorem strictRankComparison_quotientRank (hn : ∀ i, 0 < n i) :
    StrictRankComparison (quotientRank k n ω) := by
  intro a b c d X Y h
  let A := expandMatrix representative X
  let B := expandMatrix representative Y
  have he : ∀ᶠ i in ω, (A i).rank < (B i).rank := by
    have hh := Filter.Tendsto.eventually_lt
      (tendsto_ultraRank (ω := ω) (θ := representative) hn X)
      (tendsto_ultraRank (ω := ω) (θ := representative) hn Y) h
    filter_upwards [hh] with i hi
    rw [normalizedRank, normalizedRank, div_lt_div_iff_of_pos_right (by exact_mod_cast hn i)] at hi
    exact_mod_cast hi
  have hf (i : ℕ) : ∃ (P : Matrix (Fin a × Fin (n i)) (Fin c × Fin (n i)) k)
      (Q : Matrix (Fin d × Fin (n i)) (Fin b × Fin (n i)) k),
      (A i).rank < (B i).rank → P * B i * Q = A i := by
    by_cases hi : (A i).rank < (B i).rank
    · obtain ⟨P, Q, hPQ⟩ := exists_matrix_factorization _ _ hi
      exact ⟨P, Q, fun _ => hPQ⟩
    · exact ⟨0, 0, fun h' => (hi h').elim⟩
  choose P Q hpq using hf
  have h' : ∀ᶠ i in ω, P i * B i * Q i = A i := he.mono hpq
  have hh := blockProjection_eq_of_eventuallyEq h'
  rw [blockProjection_mul (fun i => P i * B i) Q, blockProjection_mul P B,
    blockProjection_expandMatrix, blockProjection_expandMatrix] at hh
  exact ⟨_, _, hh⟩

theorem isSylvesterRank_quotientRank (hn : ∀ i, 0 < n i) :
    IsSylvesterRank (quotientRank k n ω) := by
  refine ⟨fun a b X => ?_, ultraRank_zero hn representative_add,
    ultraRank_one hn representative_one,
    fun _ _ _ X Y => ultraRank_mul_le_left hn representative_add representative_mul X Y,
    fun _ _ _ X Y => ultraRank_mul_le_right hn representative_add representative_mul X Y,
    fun _ _ _ _ X Y => ultraRank_directSum hn representative_add X Y,
    fun _ _ _ _ X C Y => le_ultraRank_upperTriangular hn representative_add X C Y⟩
  exact ge_of_tendsto (tendsto_ultraRank hn X)
    (Eventually.of_forall fun i => normalizedRank_nonneg X i)

theorem isFaithful_quotientRank (hn : ∀ i, 0 < n i) :
    (quotientRank k n ω).IsFaithful := by
  intro x hx
  have ht := tendsto_ultraRank (ω := ω) (θ := representative) hn
    (Matrix.of fun _ _ => x : Matrix (Fin 1) (Fin 1) (RankUltraproduct k n ω))
  unfold quotientRank at hx
  rw [hx] at ht
  unfold normalizedRank at ht
  simp only [rank_expandMatrix_single] at ht
  simpa using (projection_eq_zero_iff (ω := ω) (representative x)).mpr ht

theorem isAlgebraRealizable_quotientRank (hn : ∀ i, 0 < n i) :
    IsAlgebraRealizable k (quotientRank k n ω) :=
  ⟨ω, n, representative, hn, representative_add, representative_mul,
    representative_smul, representative_one, fun _ _ X => tendsto_ultraRank hn X⟩

end

end B0187
