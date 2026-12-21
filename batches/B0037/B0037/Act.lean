module

public import B0037.Statements.Main
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

section Linear

variable {K : Type*} [Field K]
variable {V W V' W' V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₁]
  [Module K W₁] [AddCommGroup W₂] [Module K W₂]

theorem finrank_map_add_finrank_inf_ker [FiniteDimensional K V] (f : V →ₗ[K] W)
    (S : Submodule K V) :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := LinearMap.lift_rank_map_add_rank_inf_ker f S
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank] at h
  simp only [Cardinal.lift_natCast] at h
  exact_mod_cast h

theorem finrank_range_equiv_comp_comp (f : V →ₗ[K] W) (e : W ≃ₗ[K] W') (e' : V' ≃ₗ[K] V) :
    finrank K (LinearMap.range ((e : W →ₗ[K] W') ∘ₗ f ∘ₗ (e' : V' →ₗ[K] V))) =
      finrank K (LinearMap.range f) := by
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top f (LinearEquiv.range e'),
    LinearEquiv.finrank_map_eq]

theorem finrank_range_lower [FiniteDimensional K W₁] [FiniteDimensional K W₂]
    (T : V₁ × V₂ →ₗ[K] W₁ × W₂) (f : V₁ →ₗ[K] W₁) (g : V₂ →ₗ[K] W₂)
    (hf : ∀ x y, (T (x, y)).1 = f x) (hg : ∀ y, T (0, y) = (0, g y)) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.range g) ≤
      finrank K (LinearMap.range T) := by
  rw [← finrank_map_add_finrank_inf_ker (LinearMap.fst K W₁ W₂) (LinearMap.range T)]
  apply add_le_add
  · apply Submodule.finrank_mono
    intro z hz
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
    exact Submodule.mem_map.mpr ⟨T (x, 0), LinearMap.mem_range.mpr ⟨(x, 0), rfl⟩, by simp [hf]⟩
  · have hinj : Function.Injective (LinearMap.inr K W₁ W₂) := LinearMap.inr_injective
    rw [(Submodule.equivMapOfInjective _ hinj (LinearMap.range g)).finrank_eq]
    apply Submodule.finrank_mono
    intro z hz
    obtain ⟨_, hw, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hw
    refine Submodule.mem_inf.mpr ⟨LinearMap.mem_range.mpr ⟨(0, y), by simp [hg]⟩, ?_⟩
    simp

theorem finrank_range_diag_le [FiniteDimensional K W₁] [FiniteDimensional K W₂]
    (T : V₁ × V₂ →ₗ[K] W₁ × W₂) (f : V₁ →ₗ[K] W₁) (g : V₂ →ₗ[K] W₂)
    (hT : ∀ x y, T (x, y) = (f x, g y)) :
    finrank K (LinearMap.range T) ≤
      finrank K (LinearMap.range f) + finrank K (LinearMap.range g) := by
  have hle : LinearMap.range T ≤
      (LinearMap.range f).map (LinearMap.inl K W₁ W₂) ⊔
        (LinearMap.range g).map (LinearMap.inr K W₁ W₂) := by
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := LinearMap.mem_range.mp hz
    rw [hT]
    have : ((f x, g y) : W₁ × W₂) = LinearMap.inl K W₁ W₂ (f x) + LinearMap.inr K W₁ W₂ (g y) := by
      simp
    rw [this]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (LinearMap.mem_range_self f x))
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self g y))
  calc finrank K (LinearMap.range T)
      ≤ finrank K ↥((LinearMap.range f).map (LinearMap.inl K W₁ W₂) ⊔
          (LinearMap.range g).map (LinearMap.inr K W₁ W₂)) := Submodule.finrank_mono hle
    _ ≤ finrank K ↥((LinearMap.range f).map (LinearMap.inl K W₁ W₂)) +
          finrank K ↥((LinearMap.range g).map (LinearMap.inr K W₁ W₂)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)

theorem finrank_map_ker [FiniteDimensional K V] (Q : V →ₗ[K] W) (P : V →ₗ[K] W') :
    finrank K ((LinearMap.ker Q).map P) + finrank K (LinearMap.range Q) =
      finrank K (LinearMap.range (Q.prod P)) := by
  have h1 := finrank_map_add_finrank_inf_ker P (LinearMap.ker Q)
  have h2 := LinearMap.finrank_range_add_finrank_ker Q
  have h3 := LinearMap.finrank_range_add_finrank_ker (Q.prod P)
  rw [LinearMap.ker_prod] at h3
  omega

end Linear

section Act

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

instance finiteDimensional_submodule_restrictScalars [FiniteDimensional K M] (C : Submodule R M) :
    FiniteDimensional K C :=
  Module.Finite.of_injective (C.subtype.restrictScalars K) C.injective_subtype

theorem matAct_apply {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) (x : κ → M) (i : ι) :
    matAct (K := K) M A x i = ∑ j, A i j • x j := by
  simp [matAct]

variable (K) in
def rankOn (M : Type w) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) : ℕ :=
  finrank K (LinearMap.range (matAct (K := K) M A))

theorem normRank_mk (N : FinMod.{u, v, w} K R) {k l : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (l + 1)) R) :
    normRank N ⟨k, l, A⟩ = (rankOn K N.carrier A : ℝ) / N.dim :=
  rfl

theorem normRank_eq (N : FinMod.{u, v, w} K R) (A : Mat R) :
    normRank N A = (rankOn K N.carrier A.2.2 : ℝ) / N.dim :=
  rfl

theorem matAct_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matAct (K := K) M (1 : Matrix ι ι R) = LinearMap.id := by
  ext x i
  simp [matAct_apply, Matrix.one_apply]

theorem matAct_zero {ι κ : Type*} [Fintype κ] :
    matAct (K := K) M (0 : Matrix ι κ R) = 0 := by
  ext x i
  simp [matAct_apply]

theorem matAct_mul {ι κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix ι μ R)
    (B : Matrix μ κ R) :
    matAct (K := K) M (A * B) = (matAct (K := K) M A) ∘ₗ (matAct (K := K) M B) := by
  ext x i
  simp only [matAct_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem matAct_reindex {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ'] (e₁ : ι ≃ ι')
    (e₂ : κ ≃ κ') (A : Matrix ι κ R) :
    matAct (K := K) M (Matrix.reindex e₁ e₂ A) =
      (LinearEquiv.funCongrLeft K M e₁.symm : (ι → M) →ₗ[K] (ι' → M)) ∘ₗ
        matAct (K := K) M A ∘ₗ (LinearEquiv.funCongrLeft K M e₂ : (κ' → M) →ₗ[K] (κ → M)) := by
  ext x i
  simp only [matAct_apply, Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [← Equiv.sum_comp e₂]
  simp

theorem rankOn_reindex {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ'] (e₁ : ι ≃ ι')
    (e₂ : κ ≃ κ') (A : Matrix ι κ R) :
    rankOn K M (Matrix.reindex e₁ e₂ A) = rankOn K M A := by
  unfold rankOn
  rw [matAct_reindex]
  exact finrank_range_equiv_comp_comp _ _ _

theorem rankOn_zero {ι κ : Type*} [Fintype κ] :
    rankOn K M (0 : Matrix ι κ R) = 0 := by
  unfold rankOn
  rw [matAct_zero, LinearMap.range_zero, finrank_bot]

section Fin

variable [FiniteDimensional K M]

theorem rankOn_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    rankOn K M (1 : Matrix ι ι R) = Fintype.card ι * finrank K M := by
  unfold rankOn
  rw [matAct_one, LinearMap.range_id, finrank_top, Module.finrank_pi_fintype]
  simp

theorem rankOn_le_cols {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) :
    rankOn K M A ≤ Fintype.card κ * finrank K M := by
  unfold rankOn
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [Module.finrank_pi_fintype]
  simp

theorem rankOn_le_rows {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ R) :
    rankOn K M A ≤ Fintype.card ι * finrank K M := by
  unfold rankOn
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_pi_fintype]
  simp

theorem rankOn_mul_le_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι μ R) (B : Matrix μ κ R) : rankOn K M (A * B) ≤ rankOn K M A := by
  unfold rankOn
  rw [matAct_mul]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem rankOn_mul_le_right {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι μ R) (B : Matrix μ κ R) : rankOn K M (A * B) ≤ rankOn K M B := by
  unfold rankOn
  rw [matAct_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

omit [FiniteDimensional K M] in
theorem split_matAct_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ R) (B : Matrix ι₁ κ₂ R) (C : Matrix ι₂ κ₁ R) (D : Matrix ι₂ κ₂ R)
    (x : κ₁ → M) (y : κ₂ → M) :
    LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ K M (matAct (K := K) M (Matrix.fromBlocks A B C D)
      ((LinearEquiv.sumArrowLequivProdArrow κ₁ κ₂ K M).symm (x, y))) =
      (matAct (K := K) M A x + matAct (K := K) M B y,
        matAct (K := K) M C x + matAct (K := K) M D y) := by
  ext i <;> simp [matAct_apply, Fintype.sum_sum_type]

omit [FiniteDimensional K M] in
theorem rankOn_fromBlocks_eq {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ R) (B : Matrix ι₁ κ₂ R) (C : Matrix ι₂ κ₁ R) (D : Matrix ι₂ κ₂ R) :
    rankOn K M (Matrix.fromBlocks A B C D) = finrank K (LinearMap.range
      ((LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ K M : (ι₁ ⊕ ι₂ → M) →ₗ[K] (ι₁ → M) × (ι₂ → M)) ∘ₗ
        matAct (K := K) M (Matrix.fromBlocks A B C D) ∘ₗ
        ((LinearEquiv.sumArrowLequivProdArrow κ₁ κ₂ K M).symm :
          (κ₁ → M) × (κ₂ → M) →ₗ[K] (κ₁ ⊕ κ₂ → M)))) :=
  (finrank_range_equiv_comp_comp _ _ _).symm

theorem rankOn_fromBlocks_zero {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] (A : Matrix ι₁ κ₁ R) (D : Matrix ι₂ κ₂ R) :
    rankOn K M (Matrix.fromBlocks A 0 0 D) = rankOn K M A + rankOn K M D := by
  rw [rankOn_fromBlocks_eq]
  apply le_antisymm
  · exact finrank_range_diag_le _ (matAct (K := K) M A) (matAct (K := K) M D) fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, split_matAct_fromBlocks, matAct_zero,
        LinearMap.zero_apply, add_zero, zero_add]
  · exact finrank_range_lower _ (matAct (K := K) M A) (matAct (K := K) M D)
      (fun x y => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, split_matAct_fromBlocks, matAct_zero,
          LinearMap.zero_apply, add_zero])
      (fun y => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, split_matAct_fromBlocks, matAct_zero,
          LinearMap.zero_apply, map_zero, add_zero, zero_add])

theorem rankOn_fromBlocks_lower {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] (A : Matrix ι₁ κ₁ R) (C : Matrix ι₂ κ₁ R) (D : Matrix ι₂ κ₂ R) :
    rankOn K M A + rankOn K M D ≤ rankOn K M (Matrix.fromBlocks A 0 C D) := by
  rw [rankOn_fromBlocks_eq]
  exact finrank_range_lower _ (matAct (K := K) M A) (matAct (K := K) M D)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, split_matAct_fromBlocks, matAct_zero,
        LinearMap.zero_apply, add_zero])
    (fun y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, split_matAct_fromBlocks, matAct_zero,
        LinearMap.zero_apply, map_zero, add_zero, zero_add])

omit [FiniteDimensional K M] in
theorem rankOn_fromRows {ι₁ ι₂ κ : Type*} [Fintype κ] (A₁ : Matrix ι₁ κ R)
    (A₂ : Matrix ι₂ κ R) :
    rankOn K M (Matrix.fromRows A₁ A₂) =
      finrank K (LinearMap.range ((matAct (K := K) M A₁).prod (matAct (K := K) M A₂))) := by
  unfold rankOn
  have : (matAct (K := K) M A₁).prod (matAct (K := K) M A₂) =
      (LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ K M : (ι₁ ⊕ ι₂ → M) →ₗ[K] (ι₁ → M) × (ι₂ → M)) ∘ₗ
        matAct (K := K) M (Matrix.fromRows A₁ A₂) ∘ₗ (LinearEquiv.refl K (κ → M) :
          (κ → M) →ₗ[K] (κ → M)) := by
    ext x i <;> simp [matAct_apply]
  rw [this, finrank_range_equiv_comp_comp]

end Fin

def toMat {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ R) : Mat R :=
  ⟨Fintype.card ι, Fintype.card κ,
    Matrix.reindex ((Equiv.sumCongr (Fintype.equivFin ι) (Equiv.refl (Fin 1))).trans
        finSumFinEquiv)
      ((Equiv.sumCongr (Fintype.equivFin κ) (Equiv.refl (Fin 1))).trans finSumFinEquiv)
      (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin 1) (Fin 1) R))⟩

theorem rankOn_toMat [FiniteDimensional K M] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) : rankOn K M (toMat A).2.2 = rankOn K M A := by
  unfold toMat
  dsimp only
  rw [rankOn_reindex, rankOn_fromBlocks_zero, rankOn_zero, add_zero]

theorem normRank_toMat (N : FinMod.{u, v, w} K R) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) : normRank N (toMat A) = (rankOn K N.carrier A : ℝ) / N.dim := by
  rw [normRank_eq, rankOn_toMat]

theorem normRank_blockMat (N : FinMod.{u, v, w} K R) {k l k' l' : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (l + 1)) R) (C : Matrix (Fin (k' + 1)) (Fin (l + 1)) R)
    (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) R) :
    normRank N (blockMat A C B) =
      (rankOn K N.carrier (Matrix.fromBlocks A 0 C B) : ℝ) / N.dim := by
  rw [normRank_eq]
  unfold blockMat
  dsimp only
  rw [rankOn_reindex]

theorem normRank_isSylvester (N : FinMod.{u, v, w} K R) (hN : 0 < N.dim) :
    IsSylvester (normRank N) := by
  have hd : (0 : ℝ) < N.dim := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normRank_mk, rankOn_one, Fintype.card_fin, zero_add, one_mul]
    exact div_self hd.ne'
  · intro k l k' l' A B
    rw [normRank_blockMat, normRank_mk, normRank_mk, rankOn_fromBlocks_zero, Nat.cast_add, add_div]
  · intro k l k' l' A C B
    rw [normRank_blockMat, normRank_mk, normRank_mk, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rankOn_fromBlocks_lower A C B) hd.le
  · intro k m l A B
    rw [normRank_mk, normRank_mk, normRank_mk]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast rankOn_mul_le_left A B) hd.le,
      div_le_div_of_nonneg_right (by exact_mod_cast rankOn_mul_le_right A B) hd.le⟩

theorem normRank_nonneg (N : FinMod.{u, v, w} K R) (A : Mat R) : 0 ≤ normRank N A := by
  rw [normRank_eq]
  positivity

theorem normRank_le (N : FinMod.{u, v, w} K R) (A : Mat R) : normRank N A ≤ A.2.1 + 1 := by
  rw [normRank_eq]
  rcases Nat.eq_zero_or_pos N.dim with h | h
  · rw [h, Nat.cast_zero, div_zero]
    positivity
  · have hd : (0 : ℝ) < N.dim := by exact_mod_cast h
    rw [div_le_iff₀ hd]
    have := rankOn_le_cols (K := K) (M := N.carrier) A.2.2
    rw [Fintype.card_fin] at this
    have h2 : (rankOn K N.carrier A.2.2 : ℝ) ≤ ((A.2.1 + 1 : ℕ) : ℝ) * (N.dim : ℝ) := by
      exact_mod_cast this
    simpa using h2

end Act

end

end B0037
