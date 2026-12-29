module

public import B0187.Rank.Approximation
public import B0187.Envelope.Extension

@[expose] public section

namespace B0187

noncomputable section

open Filter Topology Matrix Statements

universe u v w

variable {k : Type w} [Field k]

theorem isLinearSoficAlgebra_of_injective {A : Type u} {D : Type v} [Ring A] [Ring D]
    [Algebra k A] [Algebra k D] (f : A →ₐ[k] D) (hf : Function.Injective f)
    (h : IsLinearSoficAlgebra k D) : IsLinearSoficAlgebra k A := by
  obtain ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, hnz⟩ := h
  refine ⟨ω, n, fun a => θ (f a), hn, fun a b => ?_, fun a b => ?_, fun c a => ?_, ?_,
    fun a ha => hnz (f a) fun h0 => ha (hf (h0.trans (map_zero f).symm))⟩
  · simpa only [map_add] using hadd (f a) (f b)
  · simpa only [map_mul] using hmul (f a) (f b)
  · simpa only [map_smul] using hsmul c (f a)
  · simpa only [map_one] using hone

theorem rank_expandMatrix_single {R : Type u} [Ring R] {n : ℕ → ℕ}
    (θ : R → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) (d : R) (i : ℕ) :
    (expandMatrix θ (Matrix.of fun _ _ => d : Matrix (Fin 1) (Fin 1) R) i).rank =
      (θ d i).rank := by
  have h : expandMatrix θ (Matrix.of fun _ _ => d : Matrix (Fin 1) (Fin 1) R) i =
      (θ d i).submatrix (Equiv.uniqueProd (Fin (n i)) (Fin 1))
        (Equiv.uniqueProd (Fin (n i)) (Fin 1)) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rfl
  rw [h, Matrix.rank_submatrix]

theorem isLinearSoficAlgebra_of_rank {D : Type v} [Ring D] [Algebra k D] (r : RankFunction D)
    (hf : r.IsFaithful) (h : IsAlgebraRealizable k r) : IsLinearSoficAlgebra k D := by
  obtain ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, hrank⟩ := h
  refine ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, fun d hd h0 => hd (hf d ?_)⟩
  have h1 := hrank 1 1 (Matrix.of fun _ _ => d)
  simp only [rank_expandMatrix_single] at h1
  exact tendsto_nhds_unique h1 h0

section Rank

variable {A : Type u} [Ring A] {n : ℕ → ℕ}

def normalizedRank (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) A) (i : ℕ) : ℝ :=
  ((expandMatrix θ X i).rank : ℝ) / n i

def ultraRank (ω : Ultrafilter ℕ) (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) :
    RankFunction A :=
  fun _ _ X => limUnder (ω : Filter ℕ) (normalizedRank θ X)

variable {ω : Ultrafilter ℕ} {θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}

omit [Ring A] in
theorem normalizedRank_nonneg {a b : ℕ} (X : Matrix (Fin a) (Fin b) A) (i : ℕ) :
    0 ≤ normalizedRank θ X i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Ring A] in
theorem normalizedRank_mem_Icc (hn : ∀ i, 0 < n i) {a b : ℕ} (X : Matrix (Fin a) (Fin b) A)
    (i : ℕ) : normalizedRank θ X i ∈ Set.Icc 0 (a : ℝ) := by
  refine ⟨normalizedRank_nonneg X i, ?_⟩
  rw [normalizedRank, div_le_iff₀ (by exact_mod_cast hn i)]
  have := Matrix.rank_le_card_height (expandMatrix θ X i)
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this

omit [Ring A] in
theorem tendsto_ultraRank (hn : ∀ i, 0 < n i) {a b : ℕ} (X : Matrix (Fin a) (Fin b) A) :
    Tendsto (normalizedRank θ X) ω (𝓝 (ultraRank ω θ a b X)) :=
  tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc ω (normalizedRank_mem_Icc hn X))

theorem rank_le_rank_add_rank_sub_real {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M N : Matrix ι κ k) : (M.rank : ℝ) ≤ N.rank + (M - N).rank := by
  have := rank_add_le_real N (M - N)
  rwa [add_sub_cancel] at this

theorem rank_fromBlocks_offDiagonal {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (B : Matrix ι κ' k) (C : Matrix ι' κ k) :
    (fromBlocks 0 B C 0).rank = B.rank + C.rank := by
  have h : (fromBlocks 0 B C 0).submatrix (Equiv.refl _) (Equiv.sumComm κ' κ) =
      fromBlocks B 0 0 C := by
    ext (i | i) (j | j) <;> rfl
  rw [← Matrix.rank_submatrix (fromBlocks 0 B C 0) (Equiv.refl _) (Equiv.sumComm κ' κ), h,
    rank_fromBlocks_zero]

theorem expandMatrix_mul_eq {l a b : ℕ} (X : Matrix (Fin l) (Fin a) A)
    (Y : Matrix (Fin a) (Fin b) A) (i : ℕ) :
    expandMatrix θ (X * Y) i = expandMatrix θ X i * expandMatrix θ Y i +
      blockMatrix fun s u => θ (∑ t, X s t * Y t u) i - ∑ t, θ (X s t) i * θ (Y t u) i := by
  have h : expandMatrix θ X i * expandMatrix θ Y i =
      blockMatrix fun s u => ∑ t, θ (X s t) i * θ (Y t u) i :=
    blockMatrix_mul (fun s t => θ (X s t) i) (fun t u => θ (Y t u) i)
  rw [h]
  ext ⟨s, x⟩ ⟨u, y⟩
  simp [expandMatrix, blockMatrix, Matrix.mul_apply]

def blockSumIndex (m s : ℕ) (ι : Type*) : (Fin m × ι) ⊕ (Fin s × ι) ≃ Fin (m + s) × ι :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

omit [Field k] in
theorem expandMatrix_upperTriangular {m b s t : ℕ} (X : Matrix (Fin m) (Fin b) A)
    (C : Matrix (Fin m) (Fin t) A) (Y : Matrix (Fin s) (Fin t) A) (i : ℕ) :
    (expandMatrix θ (upperTriangular X C Y) i).submatrix (blockSumIndex m s (Fin (n i)))
      (blockSumIndex b t (Fin (n i))) =
      fromBlocks (expandMatrix θ X i) (expandMatrix θ C i)
        (blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i) (expandMatrix θ Y i) := by
  ext (⟨x, u⟩ | ⟨x, u⟩) (⟨y, v⟩ | ⟨y, v⟩) <;>
    simp [blockSumIndex, upperTriangular, expandMatrix, blockMatrix]

omit [Field k] in
theorem expandMatrix_directSum {m b s t : ℕ} (X : Matrix (Fin m) (Fin b) A)
    (Y : Matrix (Fin s) (Fin t) A) (i : ℕ) :
    (expandMatrix θ (directSum X Y) i).submatrix (blockSumIndex m s (Fin (n i)))
      (blockSumIndex b t (Fin (n i))) =
      fromBlocks (expandMatrix θ X i) (blockMatrix fun (_ : Fin m) (_ : Fin t) => θ 0 i)
        (blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i) (expandMatrix θ Y i) := by
  ext (⟨x, u⟩ | ⟨x, u⟩) (⟨y, v⟩ | ⟨y, v⟩) <;>
    simp [blockSumIndex, directSum, expandMatrix, blockMatrix]

variable (hn : ∀ i, 0 < n i)
  (hadd : ∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i)
include hn hadd

theorem ultraRank_zero (a b : ℕ) : ultraRank ω θ a b 0 = 0 := by
  refine tendsto_nhds_unique (tendsto_ultraRank hn 0) ?_
  exact tendsto_rank_blockMatrix (fun (_ : Fin a) (_ : Fin b) => θ 0)
    fun _ _ => isNegligible_zero_of_add hadd

omit hadd in
theorem ultraRank_one (hone : IsNegligible ω fun i => θ 1 i - 1) :
    ultraRank ω θ 1 1 1 = 1 := by
  refine tendsto_nhds_unique (tendsto_ultraRank hn 1) ?_
  have e : ∀ i, normalizedRank θ (1 : Matrix (Fin 1) (Fin 1) A) i =
      ((θ 1 i).rank : ℝ) / n i := by
    intro i
    have h1 : (1 : Matrix (Fin 1) (Fin 1) A) = Matrix.of fun _ _ => 1 := by
      ext x y
      simp [Matrix.one_apply, Subsingleton.elim x y]
    rw [normalizedRank, h1, rank_expandMatrix_single]
  have hlow : Tendsto (fun i => 1 - expandedRank (fun i => θ 1 i - 1) i) ω (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hone
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun i => ?_)
    (fun i => ?_)
  · rw [e]
    simp only [expandedRank]
    have hni : (0 : ℝ) < n i := by exact_mod_cast hn i
    have h := rank_le_rank_add_rank_sub_real (1 : Matrix (Fin (n i)) (Fin (n i)) k) (θ 1 i)
    rw [Matrix.rank_one, Fintype.card_fin, ← neg_sub, rank_neg_real] at h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hni]
    linarith
  · rw [e, div_le_one (by exact_mod_cast hn i)]
    have := Matrix.rank_le_card_height (θ 1 i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this

theorem ultraRank_mul_le_left
    (hmul : ∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i) {l a b : ℕ}
    (X : Matrix (Fin l) (Fin a) A) (Y : Matrix (Fin a) (Fin b) A) :
    ultraRank ω θ l b (X * Y) ≤ ultraRank ω θ l a X := by
  have hΔ := tendsto_rank_blockMatrix (fun s u i => θ (∑ t, X s t * Y t u) i -
      ∑ t, θ (X s t) i * θ (Y t u) i)
    fun s u => isNegligible_sum_mul_of_add hadd hmul Finset.univ (fun t => X s t)
      (fun t => Y t u)
  have hX := (tendsto_ultraRank (θ := θ) (ω := ω) hn X).add hΔ
  rw [add_zero] at hX
  refine le_of_tendsto_of_tendsto' (tendsto_ultraRank hn (X * Y)) hX fun i => ?_
  rw [normalizedRank, normalizedRank, expandMatrix_mul_eq, ← add_div]
  refine div_le_div_of_nonneg_right ((rank_add_le_real _ _).trans ?_) (Nat.cast_nonneg _)
  have := Matrix.rank_mul_le_left (expandMatrix θ X i) (expandMatrix θ Y i)
  have : ((expandMatrix θ X i * expandMatrix θ Y i).rank : ℝ) ≤ (expandMatrix θ X i).rank := by
    exact_mod_cast this
  linarith

theorem ultraRank_mul_le_right
    (hmul : ∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i) {l a b : ℕ}
    (X : Matrix (Fin l) (Fin a) A) (Y : Matrix (Fin a) (Fin b) A) :
    ultraRank ω θ l b (X * Y) ≤ ultraRank ω θ a b Y := by
  have hΔ := tendsto_rank_blockMatrix (fun s u i => θ (∑ t, X s t * Y t u) i -
      ∑ t, θ (X s t) i * θ (Y t u) i)
    fun s u => isNegligible_sum_mul_of_add hadd hmul Finset.univ (fun t => X s t)
      (fun t => Y t u)
  have hY := (tendsto_ultraRank (θ := θ) (ω := ω) hn Y).add hΔ
  rw [add_zero] at hY
  refine le_of_tendsto_of_tendsto' (tendsto_ultraRank hn (X * Y)) hY fun i => ?_
  rw [normalizedRank, normalizedRank, expandMatrix_mul_eq, ← add_div]
  refine div_le_div_of_nonneg_right ((rank_add_le_real _ _).trans ?_) (Nat.cast_nonneg _)
  have := Matrix.rank_mul_le_right (expandMatrix θ X i) (expandMatrix θ Y i)
  have : ((expandMatrix θ X i * expandMatrix θ Y i).rank : ℝ) ≤ (expandMatrix θ Y i).rank := by
    exact_mod_cast this
  linarith

theorem ultraRank_directSum {m b s t : ℕ} (X : Matrix (Fin m) (Fin b) A)
    (Y : Matrix (Fin s) (Fin t) A) :
    ultraRank ω θ (m + s) (b + t) (directSum X Y) =
      ultraRank ω θ m b X + ultraRank ω θ s t Y := by
  set P : ℕ → ℝ := fun i =>
    ((blockMatrix fun (_ : Fin m) (_ : Fin t) => θ 0 i).rank : ℝ) / n i +
      ((blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i).rank : ℝ) / n i
  have hP : Tendsto P ω (𝓝 0) := by
    have := (tendsto_rank_blockMatrix (fun (_ : Fin m) (_ : Fin t) => θ 0)
      fun _ _ => isNegligible_zero_of_add hadd).add
      (tendsto_rank_blockMatrix (fun (_ : Fin s) (_ : Fin b) => θ 0)
        fun _ _ => isNegligible_zero_of_add hadd)
    rwa [add_zero] at this
  have hXY := (tendsto_ultraRank (θ := θ) (ω := ω) hn X).add
    (tendsto_ultraRank (θ := θ) (ω := ω) hn Y)
  have key : ∀ i, |normalizedRank θ (directSum X Y) i -
      (normalizedRank θ X i + normalizedRank θ Y i)| ≤ P i := by
    intro i
    set F := fromBlocks (expandMatrix θ X i) 0 0 (expandMatrix θ Y i)
    set G := fromBlocks 0 (blockMatrix fun (_ : Fin m) (_ : Fin t) => θ 0 i)
      (blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i) 0
    have hsplit : fromBlocks (expandMatrix θ X i)
        (blockMatrix fun (_ : Fin m) (_ : Fin t) => θ 0 i)
        (blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i) (expandMatrix θ Y i) = F + G := by
      ext (x | x) (y | y) <;> simp [F, G]
    have hr : ((expandMatrix θ (directSum X Y) i).rank : ℝ) = ((F + G).rank : ℝ) := by
      rw [← hsplit, ← expandMatrix_directSum X Y i, Matrix.rank_submatrix]
    have h₁ := rank_add_le_real F G
    have h₂ := rank_le_rank_add_rank_sub_real F (F + G)
    rw [sub_add_cancel_left, rank_neg_real] at h₂
    have hF : (F.rank : ℝ) = (expandMatrix θ X i).rank + (expandMatrix θ Y i).rank := by
      simp only [F]
      rw [rank_fromBlocks_zero, Nat.cast_add]
    have hG : (G.rank : ℝ) = (blockMatrix fun (_ : Fin m) (_ : Fin t) => θ 0 i).rank +
        (blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i).rank := by
      simp only [G]
      rw [rank_fromBlocks_offDiagonal, Nat.cast_add]
    have hni : (0 : ℝ) < n i := by exact_mod_cast hn i
    have hnum : |((expandMatrix θ (directSum X Y) i).rank : ℝ) -
        ((expandMatrix θ X i).rank + (expandMatrix θ Y i).rank)| ≤
        (blockMatrix fun (_ : Fin m) (_ : Fin t) => θ 0 i).rank +
          (blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i).rank := by
      rw [hr, abs_le]
      constructor <;> linarith
    have e : normalizedRank θ (directSum X Y) i - (normalizedRank θ X i +
        normalizedRank θ Y i) = (((expandMatrix θ (directSum X Y) i).rank : ℝ) -
          ((expandMatrix θ X i).rank + (expandMatrix θ Y i).rank)) / n i := by
      simp only [normalizedRank]
      ring
    rw [e, abs_div, abs_of_pos hni]
    simp only [P]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnum hni.le
  have hdiff : Tendsto (fun i => normalizedRank θ (directSum X Y) i -
      (normalizedRank θ X i + normalizedRank θ Y i)) ω (𝓝 0) :=
    squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact key i) hP
  have := hdiff.add hXY
  simp only [sub_add_cancel, zero_add] at this
  exact tendsto_nhds_unique (tendsto_ultraRank hn _) this

theorem le_ultraRank_upperTriangular {m b s t : ℕ} (X : Matrix (Fin m) (Fin b) A)
    (C : Matrix (Fin m) (Fin t) A) (Y : Matrix (Fin s) (Fin t) A) :
    ultraRank ω θ m b X + ultraRank ω θ s t Y ≤
      ultraRank ω θ (m + s) (b + t) (upperTriangular X C Y) := by
  have hP := tendsto_rank_blockMatrix (fun (_ : Fin s) (_ : Fin b) => θ 0)
    fun _ _ => isNegligible_zero_of_add hadd
  have hT := (tendsto_ultraRank (θ := θ) (ω := ω) hn (upperTriangular X C Y)).add hP
  rw [add_zero] at hT
  refine le_of_tendsto_of_tendsto' ((tendsto_ultraRank hn X).add (tendsto_ultraRank hn Y))
    hT fun i => ?_
  have hni : (0 : ℝ) < n i := by exact_mod_cast hn i
  set B := blockMatrix fun (_ : Fin s) (_ : Fin b) => θ 0 i
  set F := fromBlocks (expandMatrix θ X i) (expandMatrix θ C i) B (expandMatrix θ Y i)
  set F' := fromBlocks (expandMatrix θ X i) (expandMatrix θ C i) 0 (expandMatrix θ Y i)
  set G : Matrix (Fin m × Fin (n i) ⊕ Fin s × Fin (n i)) (Fin b × Fin (n i) ⊕ Fin t × Fin (n i))
    k := fromBlocks 0 0 B 0
  have hsplit : F' = F - G := by
    ext (x | x) (y | y) <;> simp [F, F', G]
  have h₁ := rank_le_rank_add_rank_sub_real F' F
  have hFG : F' - F = -G := by
    rw [hsplit]
    abel
  rw [hFG, rank_neg_real] at h₁
  have hG : (G.rank : ℝ) = B.rank := by
    simp only [G]
    rw [rank_fromBlocks_offDiagonal, Matrix.rank_zero]
    simp
  have hF : (F.rank : ℝ) = (expandMatrix θ (upperTriangular X C Y) i).rank := by
    rw [show F = _ from (expandMatrix_upperTriangular X C Y i).symm, Matrix.rank_submatrix]
  have h₂ : ((expandMatrix θ X i).rank : ℝ) + (expandMatrix θ Y i).rank ≤ F'.rank := by
    exact_mod_cast rank_fromBlocks_le (expandMatrix θ X i) (expandMatrix θ C i)
      (expandMatrix θ Y i)
  simp only [normalizedRank]
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hni]
  linarith

omit hn hadd in
theorem exists_rank_of_isLinearSoficAlgebra [Algebra k A] (h : IsLinearSoficAlgebra k A) :
    ∃ r : RankFunction A, IsSylvesterRank r ∧ r.IsFaithful ∧ IsAlgebraRealizable k r := by
  obtain ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, hnz⟩ := h
  refine ⟨ultraRank ω θ, ⟨fun a b X => ?_, ultraRank_zero hn hadd, ultraRank_one hn hone,
    fun l a b X Y => ultraRank_mul_le_left hn hadd hmul X Y,
    fun l a b X Y => ultraRank_mul_le_right hn hadd hmul X Y,
    fun m b s t X Y => ultraRank_directSum hn hadd X Y,
    fun m b s t X C Y => le_ultraRank_upperTriangular hn hadd X C Y⟩, fun d hd => ?_,
    ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, fun a b X => tendsto_ultraRank hn X⟩⟩
  · exact ge_of_tendsto (tendsto_ultraRank hn X)
      (Eventually.of_forall fun i => normalizedRank_nonneg X i)
  · by_contra hd0
    apply hnz d hd0
    have h1 := tendsto_ultraRank (θ := θ) (ω := ω) hn
      (Matrix.of fun _ _ => d : Matrix (Fin 1) (Fin 1) A)
    rw [hd] at h1
    have e : ∀ i, normalizedRank θ (Matrix.of fun _ _ => d : Matrix (Fin 1) (Fin 1) A) i =
        expandedRank (θ d) i := fun i => by
      simp only [normalizedRank, rank_expandMatrix_single, expandedRank]
    exact Filter.Tendsto.congr e h1

end Rank

end

end B0187
