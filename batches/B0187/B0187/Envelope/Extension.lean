module

public import B0187.Envelope.Comparison
public import B0187.Rank.Blocks
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0187

noncomputable section

open Filter Topology Statements

universe u

section Limits

theorem exists_tendsto_of_mem_Icc (ω : Ultrafilter ℕ) {g : ℕ → ℝ} {c d : ℝ}
    (h : ∀ m, g m ∈ Set.Icc c d) : ∃ x, Tendsto g ω (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (ω.map g)
    (by rw [le_principal_iff, Ultrafilter.coe_map]; exact Filter.mem_map.2 (Filter.univ_mem' h))
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x, hx⟩

def hyperLimit (g : ℕ → ℝ) : ℝ :=
  limUnder ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) g

theorem tendsto_hyperLimit {g : ℕ → ℝ} {c d : ℝ} (h : ∀ m, g m ∈ Set.Icc c d) :
    Tendsto g (hyperfilter ℕ) (𝓝 (hyperLimit g)) :=
  tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc _ h)

theorem eventually_one_le_hyperfilter : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ m :=
  (eventually_ge_atTop 1).filter_mono Nat.hyperfilter_le_atTop

theorem tendsto_div_two_pow (K : ℝ) :
    Tendsto (fun m : ℕ => K / 2 ^ m) (hyperfilter ℕ) (𝓝 0) :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mono_left
    Nat.hyperfilter_le_atTop

theorem le_of_le_add_div_two_pow {g g' : ℕ → ℝ} {x x' K : ℝ}
    (hg : Tendsto g (hyperfilter ℕ) (𝓝 x)) (hg' : Tendsto g' (hyperfilter ℕ) (𝓝 x'))
    (h : ∀ m, 1 ≤ m → g m ≤ g' m + K / 2 ^ m) : x ≤ x' := by
  have h' := hg'.add (tendsto_div_two_pow K)
  rw [add_zero] at h'
  exact le_of_tendsto_of_tendsto hg h' (eventually_one_le_hyperfilter.mono fun m hm => h m hm)

end Limits

variable {A : Type u} [Ring A]

def expressionRank (ρ : RankFunction A) (β : ℕ → A) (m : ℕ) {a b : ℕ}
    (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) : ℝ :=
  ρ (a * 2 ^ m) (b * 2 ^ m) (blockExpand (P.map (truncationHom β m))) / 2 ^ m

theorem exists_rank_truncationHom_sub_le (β : ℕ → A) (p p' : FreeRing (Fin 4 ⊕ A))
    (h : evaluation β p = evaluation β p') :
    ∃ K : ℕ, ∀ m, 1 ≤ m → ∀ ρ : RankFunction A, IsSylvesterRank ρ →
      ρ (2 ^ m) (2 ^ m) (truncationHom β m p - truncationHom β m p') ≤ K := by
  classical
  obtain ⟨C, _, hC⟩ := controlled β p
  obtain ⟨C', _, hC'⟩ := controlled β p'
  refine ⟨C + C', fun m hm ρ hρ => ?_⟩
  refine (rank_le_card_of_columns hρ _ (exceptions m (evaluation β p) (truncationHom β m p) ∪
    exceptions m (evaluation β p') (truncationHom β m p')) fun i j hj => ?_).trans ?_
  · rw [Finset.mem_union, not_or, mem_exceptions, mem_exceptions, not_not, not_not] at hj
    rw [Matrix.sub_apply, sub_eq_zero]
    exact column_eq_of_agreeOnResidueClass hj.1 (by rw [h]; exact hj.2) i
  · exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add (hC m hm).1 (hC' m hm).1)

theorem exists_abs_expressionRank_sub_le (β : ℕ → A) {a b : ℕ}
    (P P' : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A)))
    (h : P.map (evaluation β) = P'.map (evaluation β)) :
    ∃ K : ℝ, ∀ m, 1 ≤ m → ∀ ρ : RankFunction A, IsSylvesterRank ρ →
      |expressionRank ρ β m P - expressionRank ρ β m P'| ≤ K / 2 ^ m := by
  have he : ∀ s t, evaluation β (P s t) = evaluation β (P' s t) := fun s t => by
    simpa using congrFun (congrFun h s) t
  choose K hK using fun p : Fin a × Fin b => exists_rank_truncationHom_sub_le β _ _ (he p.1 p.2)
  refine ⟨∑ s, ∑ t, (K (s, t) : ℝ), fun m hm ρ hρ => ?_⟩
  have hq : (0 : ℝ) < 2 ^ m := by positivity
  have hD : ρ (a * 2 ^ m) (b * 2 ^ m) (blockExpand (P.map (truncationHom β m)) -
      blockExpand (P'.map (truncationHom β m))) ≤ ∑ s, ∑ t, (K (s, t) : ℝ) := by
    rw [← blockExpand_sub]
    refine (hρ.rank_blockExpand_le _).trans (Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum fun t _ => ?_)
    simpa using hK (s, t) m hm ρ hρ
  have e₁ := hρ.rank_le_rank_add_rank_sub (blockExpand (P.map (truncationHom β m)))
    (blockExpand (P'.map (truncationHom β m)))
  have e₂ := hρ.rank_le_rank_add_rank_sub (blockExpand (P'.map (truncationHom β m)))
    (blockExpand (P.map (truncationHom β m)))
  rw [hρ.rank_sub_comm] at e₂
  rw [expressionRank, expressionRank, ← sub_div, abs_div, abs_of_pos hq,
    div_le_div_iff_of_pos_right hq, abs_le]
  constructor <;> linarith

section Expressions

variable {ρ : RankFunction A} (hρ : IsSylvesterRank ρ) (β : ℕ → A)
include hρ

theorem expressionRank_mem_Icc (m : ℕ) {a b : ℕ}
    (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) :
    expressionRank ρ β m P ∈ Set.Icc 0 (a : ℝ) := by
  have hq : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨div_nonneg (hρ.nonneg _ _ _) hq.le, ?_⟩
  rw [expressionRank, div_le_iff₀ hq]
  have := hρ.rank_le_rows (blockExpand (P.map (truncationHom β m)))
  push_cast at this
  exact this

theorem expressionRank_mul_le_left (m : ℕ) {l a b : ℕ}
    (P : Matrix (Fin l) (Fin a) (FreeRing (Fin 4 ⊕ A)))
    (Q : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) :
    expressionRank ρ β m (P * Q) ≤ expressionRank ρ β m P := by
  rw [expressionRank, expressionRank, Matrix.map_mul, blockExpand_mul]
  exact div_le_div_of_nonneg_right (hρ.mul_le_left _ _ _ _ _) (by positivity)

theorem expressionRank_mul_le_right (m : ℕ) {l a b : ℕ}
    (P : Matrix (Fin l) (Fin a) (FreeRing (Fin 4 ⊕ A)))
    (Q : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) :
    expressionRank ρ β m (P * Q) ≤ expressionRank ρ β m Q := by
  rw [expressionRank, expressionRank, Matrix.map_mul, blockExpand_mul]
  exact div_le_div_of_nonneg_right (hρ.mul_le_right _ _ _ _ _) (by positivity)

theorem expressionRank_directSum (m : ℕ) {a b c d : ℕ}
    (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A)))
    (Q : Matrix (Fin c) (Fin d) (FreeRing (Fin 4 ⊕ A))) :
    expressionRank ρ β m (directSum P Q) = expressionRank ρ β m P + expressionRank ρ β m Q := by
  rw [expressionRank, expressionRank, expressionRank, directSum_map,
    hρ.rank_blockExpand_directSum, add_div]

theorem le_expressionRank_upperTriangular (m : ℕ) {a b c d : ℕ}
    (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A)))
    (C : Matrix (Fin a) (Fin d) (FreeRing (Fin 4 ⊕ A)))
    (Q : Matrix (Fin c) (Fin d) (FreeRing (Fin 4 ⊕ A))) :
    expressionRank ρ β m P + expressionRank ρ β m Q ≤
      expressionRank ρ β m (upperTriangular P C Q) := by
  rw [expressionRank, expressionRank, expressionRank, upperTriangular_map, ← add_div]
  exact div_le_div_of_nonneg_right (hρ.le_rank_blockExpand_upperTriangular _ _ _)
    (by positivity)

theorem expressionRank_zero (m : ℕ) {a b : ℕ} :
    expressionRank ρ β m (0 : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) = 0 := by
  rw [expressionRank, Matrix.map_zero _ (map_zero (truncationHom β m)), blockExpand_zero,
    hρ.zero, zero_div]

theorem expressionRank_one (m : ℕ) :
    expressionRank ρ β m (1 : Matrix (Fin 1) (Fin 1) (FreeRing (Fin 4 ⊕ A))) = 1 := by
  rw [expressionRank, Matrix.map_one _ (map_zero (truncationHom β m))
    (map_one (truncationHom β m)), blockExpand_one, hρ.rank_one_eq]
  push_cast
  field_simp

theorem expressionRank_constants (m : ℕ) {a b : ℕ} (X : Matrix (Fin a) (Fin b) A) :
    expressionRank ρ β m (X.map fun x => FreeRing.of (Sum.inr x)) = ρ a b X := by
  have h : (X.map fun x => FreeRing.of (Sum.inr x)).map (truncationHom β m) =
      X.map fun x => Matrix.diagonal fun _ : Fin (2 ^ m) => x := by
    ext s t
    simp [truncationHom]
  rw [expressionRank, h, hρ.rank_blockExpand_diagonal]
  push_cast
  field_simp

end Expressions

def limitRank (ρ : RankFunction A) (β : ℕ → A) {a b : ℕ}
    (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) : ℝ :=
  hyperLimit fun m => expressionRank ρ β m P

section LimitRank

variable {ρ : RankFunction A} (hρ : IsSylvesterRank ρ) (β : ℕ → A)
include hρ

theorem tendsto_limitRank {a b : ℕ} (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A))) :
    Tendsto (fun m => expressionRank ρ β m P) (hyperfilter ℕ) (𝓝 (limitRank ρ β P)) :=
  tendsto_hyperLimit fun m => expressionRank_mem_Icc hρ β m P

theorem limitRank_congr {a b : ℕ} (P P' : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A)))
    (h : P.map (evaluation β) = P'.map (evaluation β)) : limitRank ρ β P = limitRank ρ β P' := by
  obtain ⟨K, hK⟩ := exists_abs_expressionRank_sub_le β P P' h
  refine le_antisymm (le_of_le_add_div_two_pow (K := K) (tendsto_limitRank hρ β P)
    (tendsto_limitRank hρ β P') fun m hm => ?_) (le_of_le_add_div_two_pow (K := K)
    (tendsto_limitRank hρ β P') (tendsto_limitRank hρ β P) fun m hm => ?_)
  · have := (abs_sub_le_iff.1 (hK m hm ρ hρ)).1
    linarith
  · have := (abs_sub_le_iff.1 (hK m hm ρ hρ)).2
    linarith

theorem limitRank_eq_of_forall {a b : ℕ} (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A)))
    {c : ℝ} (h : ∀ m, expressionRank ρ β m P = c) : limitRank ρ β P = c :=
  tendsto_nhds_unique (tendsto_limitRank hρ β P) (by simp only [h]; exact tendsto_const_nhds)

theorem limitRank_mono {a b c d : ℕ} (P : Matrix (Fin a) (Fin b) (FreeRing (Fin 4 ⊕ A)))
    (Q : Matrix (Fin c) (Fin d) (FreeRing (Fin 4 ⊕ A)))
    (h : ∀ m, expressionRank ρ β m P ≤ expressionRank ρ β m Q) :
    limitRank ρ β P ≤ limitRank ρ β Q :=
  le_of_tendsto_of_tendsto' (tendsto_limitRank hρ β P) (tendsto_limitRank hρ β Q) h

end LimitRank

section Subring

variable (S : Subring (Operator A)) (β : ℕ → A)
  (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))

def expressionOf (d : S) : FreeRing (Fin 4 ⊕ A) :=
  Classical.choose (RingHom.mem_range.1 (closure_le_range_evaluation β (hS d.2)))

theorem evaluation_expressionOf (d : S) : evaluation β (expressionOf S β hS d) = d :=
  Classical.choose_spec (RingHom.mem_range.1 (closure_le_range_evaluation β (hS d.2)))

theorem map_expressionOf {a b : ℕ} (X : Matrix (Fin a) (Fin b) S) :
    (X.map (expressionOf S β hS)).map (evaluation β) = X.map S.subtype := by
  ext s t
  simp [evaluation_expressionOf]

def extendedRank (ρ : RankFunction A) : RankFunction S :=
  fun _ _ X => limitRank ρ β (X.map (expressionOf S β hS))

theorem extendedRank_apply (ρ : RankFunction A) {a b : ℕ} (X : Matrix (Fin a) (Fin b) S) :
    extendedRank S β hS ρ a b X = limitRank ρ β (X.map (expressionOf S β hS)) := rfl

variable {ρ : RankFunction A} (hρ : IsSylvesterRank ρ)
include hρ

theorem isSylvesterRank_extendedRank : IsSylvesterRank (extendedRank S β hS ρ) where
  nonneg a b X := ge_of_tendsto (tendsto_limitRank hρ β _)
    (Eventually.of_forall fun m => (expressionRank_mem_Icc hρ β m _).1)
  zero a b := by
    rw [extendedRank_apply]
    refine (limitRank_congr hρ β _ 0 ?_).trans
      (limitRank_eq_of_forall hρ β _ fun m => expressionRank_zero hρ β m)
    rw [map_expressionOf, Matrix.map_zero _ (map_zero S.subtype),
      Matrix.map_zero _ (map_zero (evaluation β))]
  one := by
    rw [extendedRank_apply]
    refine (limitRank_congr hρ β _ 1 ?_).trans
      (limitRank_eq_of_forall hρ β _ fun m => expressionRank_one hρ β m)
    rw [map_expressionOf, Matrix.map_one _ (map_zero S.subtype) (map_one S.subtype),
      Matrix.map_one _ (map_zero (evaluation β)) (map_one (evaluation β))]
  mul_le_left l a b X Y := by
    rw [extendedRank_apply, extendedRank_apply]
    refine (limitRank_congr hρ β _
      (X.map (expressionOf S β hS) * Y.map (expressionOf S β hS)) ?_).trans_le
      (limitRank_mono hρ β _ _ fun m => expressionRank_mul_le_left hρ β m _ _)
    simp only [Matrix.map_mul, map_expressionOf]
  mul_le_right l a b X Y := by
    rw [extendedRank_apply, extendedRank_apply]
    refine (limitRank_congr hρ β _
      (X.map (expressionOf S β hS) * Y.map (expressionOf S β hS)) ?_).trans_le
      (limitRank_mono hρ β _ _ fun m => expressionRank_mul_le_right hρ β m _ _)
    simp only [Matrix.map_mul, map_expressionOf]
  rank_directSum a b c d X Y := by
    rw [extendedRank_apply, extendedRank_apply, extendedRank_apply]
    refine (limitRank_congr hρ β _
      (directSum (X.map (expressionOf S β hS)) (Y.map (expressionOf S β hS))) ?_).trans ?_
    · simp only [map_expressionOf, directSum_map]
    · refine tendsto_nhds_unique (tendsto_limitRank hρ β _) ?_
      simp only [expressionRank_directSum hρ]
      exact (tendsto_limitRank hρ β _).add (tendsto_limitRank hρ β _)
  le_rank_upperTriangular a b c d X C Y := by
    rw [extendedRank_apply, extendedRank_apply, extendedRank_apply]
    refine le_trans ?_ (limitRank_congr hρ β _
      (upperTriangular (X.map (expressionOf S β hS)) (C.map (expressionOf S β hS))
        (Y.map (expressionOf S β hS))) ?_).symm.le
    · exact le_of_tendsto_of_tendsto'
        ((tendsto_limitRank hρ β _).add (tendsto_limitRank hρ β _))
        (tendsto_limitRank hρ β _) fun m => le_expressionRank_upperTriangular hρ β m _ _ _
    · simp only [map_expressionOf, upperTriangular_map]

theorem comap_extendedRank (hsc : ∀ a, scalar a ∈ S) :
    RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc)
      (extendedRank S β hS ρ) = ρ := by
  funext a b X
  rw [RankFunction.comap, extendedRank_apply]
  refine (limitRank_congr hρ β _ (X.map fun x => FreeRing.of (Sum.inr x)) ?_).trans
    (limitRank_eq_of_forall hρ β _ fun m => expressionRank_constants hρ β m X)
  ext s t
  simp only [Matrix.map_apply, evaluation_expressionOf]
  simp [evaluation]

end Subring

end

end B0187
