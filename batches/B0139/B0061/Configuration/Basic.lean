module

public import B0061.Submodular
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0061

open Finset Matrix

section Span

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

private theorem finrank_span_image_submodular {γ : Type*} [DecidableEq γ] (v : γ → V)
    (A B : Finset γ) :
    Module.finrank K (Submodule.span K (v '' ↑(A ∩ B))) +
        Module.finrank K (Submodule.span K (v '' ↑(A ∪ B))) ≤
      Module.finrank K (Submodule.span K (v '' ↑A)) +
        Module.finrank K (Submodule.span K (v '' ↑B)) := by
  have h1 : Submodule.span K (v '' ↑(A ∩ B)) ≤
      Submodule.span K (v '' ↑A) ⊓ Submodule.span K (v '' ↑B) :=
    le_inf (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  have h2 : Submodule.span K (v '' ↑(A ∪ B)) =
      Submodule.span K (v '' ↑A) ⊔ Submodule.span K (v '' ↑B) := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (v '' ↑A))
    (Submodule.span K (v '' ↑B))
  have h4 := Submodule.finrank_mono h1
  rw [h2]
  omega

private theorem finrank_span_insert (v : V) (s : Set V) :
    (Module.finrank K (Submodule.span K (insert v s)) = Module.finrank K (Submodule.span K s) ∨
      Module.finrank K (Submodule.span K (insert v s)) =
        Module.finrank K (Submodule.span K s) + 1) ∧
    (Module.finrank K (Submodule.span K (insert v s)) =
        Module.finrank K (Submodule.span K s) + 1 ↔ v ∉ Submodule.span K s) := by
  rw [Submodule.span_insert]
  by_cases hv : v ∈ Submodule.span K s
  · have h : K ∙ v ⊔ Submodule.span K s = Submodule.span K s :=
      sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem v _).mpr hv)
    rw [h]
    exact ⟨Or.inl rfl, by simp [hv]⟩
  · have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
    have hd : K ∙ v ⊓ Submodule.span K s = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hv0).mpr hv).symm
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) (Submodule.span K s)
    rw [hd, finrank_bot, finrank_span_singleton hv0, add_zero] at h3
    refine ⟨Or.inr (by omega), ?_⟩
    simp only [hv, not_false_eq_true, iff_true]
    omega

theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[K] W) (p : Submodule K V) :
    Module.finrank K (p.map f) + Module.finrank K (p ⊓ LinearMap.ker f : Submodule K V) =
      Module.finrank K p := by
  have h := LinearMap.lift_rank_map_add_rank_inf_ker f p
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    Cardinal.lift_natCast, Cardinal.lift_natCast, Cardinal.lift_natCast] at h
  exact_mod_cast h

theorem finrank_add_finrank_map_le (A B : Submodule K V) (f : V →ₗ[K] W)
    (hA : A ≤ LinearMap.ker f) :
    Module.finrank K A + Module.finrank K (B.map f) ≤ Module.finrank K ↥(A ⊔ B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := finrank_map_add_finrank_inf_ker f B
  have h3 : Module.finrank K ↥(A ⊓ B) ≤ Module.finrank K ↥(B ⊓ LinearMap.ker f) :=
    Submodule.finrank_mono fun v hv =>
      Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hv).2, hA (Submodule.mem_inf.mp hv).1⟩
  omega

end Span

section Configuration

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

omit [Fintype ι] in
theorem image_cfgVec (C : Matrix ι ι K) (S T : Finset ι) :
    cfgVec C '' ↑(S.disjSum T) = (fun x => (Pi.single x 1 : ι → K)) '' ↑S ∪ C.col '' ↑T := by
  ext v
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_union]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases y with i | j
    · exact Or.inl ⟨i, Finset.inl_mem_disjSum.mp hy, rfl⟩
    · exact Or.inr ⟨j, Finset.inr_mem_disjSum.mp hy, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨Sum.inl i, Finset.inl_mem_disjSum.mpr hi, rfl⟩
    · exact ⟨Sum.inr j, Finset.inr_mem_disjSum.mpr hj, rfl⟩

omit [Fintype ι] in
theorem image_cfgVec_insert_left (C : Matrix ι ι K) (x : ι) (S T : Finset ι) :
    cfgVec C '' ↑((insert x S).disjSum T) =
      insert (Pi.single x 1 : ι → K) (cfgVec C '' ↑(S.disjSum T)) := by
  rw [image_cfgVec, image_cfgVec, Finset.coe_insert, Set.image_insert_eq, Set.insert_union]

theorem cfgRank_le_card (C : Matrix ι ι K) (S T : Finset ι) :
    cfgRank C S T ≤ S.card + T.card := by
  classical
  have h := finrank_span_finset_le_card (R := K) ((S.disjSum T).image (cfgVec C))
  rw [Finset.coe_image] at h
  exact h.trans (Finset.card_image_le.trans (le_of_eq (Finset.card_disjSum S T)))

theorem cfgRank_le_card_univ (C : Matrix ι ι K) (S T : Finset ι) :
    cfgRank C S T ≤ Fintype.card ι :=
  (Submodule.finrank_le _).trans (le_of_eq (Module.finrank_fintype_fun_eq_card K))

theorem cfgRank_mono_left (C : Matrix ι ι K) (T : Finset ι) :
    Monotone (fun S => cfgRank C S T) := fun _ _ h =>
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono
    (Finset.coe_subset.mpr (Finset.disjSum_mono h (Finset.Subset.refl T)))))

theorem cfgRank_mono_right (C : Matrix ι ι K) (S : Finset ι) :
    Monotone (fun T => cfgRank C S T) := fun _ _ h =>
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono
    (Finset.coe_subset.mpr (Finset.disjSum_mono (Finset.Subset.refl S) h))))

omit [Fintype ι] in
private theorem disjSum_inter_disjSum (S S' T T' : Finset ι) :
    S.disjSum T ∩ S'.disjSum T' = (S ∩ S').disjSum (T ∩ T') := by
  ext (a | b) <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]

omit [Fintype ι] in
private theorem disjSum_union_disjSum (S S' T T' : Finset ι) :
    S.disjSum T ∪ S'.disjSum T' = (S ∪ S').disjSum (T ∪ T') := by
  ext (a | b) <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]

theorem cfgRank_submodular_left (C : Matrix ι ι K) (T : Finset ι) :
    Submodular (fun S => (cfgRank C S T : ℝ)) := fun S S' => by
  have h := finrank_span_image_submodular (K := K) (cfgVec C) (S.disjSum T) (S'.disjSum T)
  rw [disjSum_inter_disjSum, disjSum_union_disjSum, Finset.inter_self, Finset.union_self] at h
  have h' : cfgRank C (S ∩ S') T + cfgRank C (S ∪ S') T ≤ cfgRank C S T + cfgRank C S' T := h
  show (cfgRank C (S ∩ S') T : ℝ) + cfgRank C (S ∪ S') T ≤ cfgRank C S T + cfgRank C S' T
  exact_mod_cast h'

theorem cfgRank_submodular_right (C : Matrix ι ι K) (S : Finset ι) :
    Submodular (fun T => (cfgRank C S T : ℝ)) := fun T T' => by
  have h := finrank_span_image_submodular (K := K) (cfgVec C) (S.disjSum T) (S.disjSum T')
  rw [disjSum_inter_disjSum, disjSum_union_disjSum, Finset.inter_self, Finset.union_self] at h
  have h' : cfgRank C S (T ∩ T') + cfgRank C S (T ∪ T') ≤ cfgRank C S T + cfgRank C S T' := h
  show (cfgRank C S (T ∩ T') : ℝ) + cfgRank C S (T ∪ T') ≤ cfgRank C S T + cfgRank C S T'
  exact_mod_cast h'

theorem cfgRank_insert_left (C : Matrix ι ι K) (x : ι) (S T : Finset ι) :
    cfgRank C (insert x S) T = cfgRank C S T ∨ cfgRank C (insert x S) T = cfgRank C S T + 1 := by
  unfold cfgRank
  rw [image_cfgVec_insert_left]
  exact (finrank_span_insert _ _).1

theorem cfgRank_insert_left_eq_iff (C : Matrix ι ι K) (x : ι) (S T : Finset ι) :
    cfgRank C (insert x S) T = cfgRank C S T + 1 ↔
      (Pi.single x 1 : ι → K) ∉ Submodule.span K (cfgVec C '' ↑(S.disjSum T)) := by
  unfold cfgRank
  rw [image_cfgVec_insert_left]
  exact (finrank_span_insert _ _).2

theorem cfgRank_eq (C : Matrix ι ι K) (S T : Finset ι) :
    cfgRank C S T = S.card + (C.submatrix ((↑) : ↥Sᶜ → ι) ((↑) : ↥T → ι)).rank := by
  obtain ⟨π, hπ⟩ : ∃ π : (ι → K) →ₗ[K] (↥Sᶜ → K),
      π = LinearMap.funLeft K K ((↑) : ↥Sᶜ → ι) := ⟨_, rfl⟩
  have hπv : ∀ (v : ι → K) (i : ↥Sᶜ), π v i = v i := fun v i => by
    rw [hπ]
    rfl
  have hker : LinearMap.ker π = Submodule.span K
      ((fun x : ι => (Pi.single x (1 : K) : ι → K)) '' (S : Set ι)) := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv' : ∀ x, x ∉ S → v x = 0 := fun x hx => by
        rw [← hπv v ⟨x, Finset.mem_compl.mpr hx⟩, hv, Pi.zero_apply]
      rw [pi_eq_sum_univ' v]
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases hx : x ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      · rw [hv' x hx, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext i
      rw [hπv, Pi.zero_apply]
      have hne : (i : ι) ≠ x := fun h => Finset.mem_compl.mp i.2 (h ▸ hx)
      exact Pi.single_eq_of_ne hne 1
  have hsurj : Function.Surjective π := by
    rw [hπ]
    exact LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl] at hrn
  have hS := Finset.card_le_univ S
  have hV : Submodule.span K (cfgVec C '' ↑(S.disjSum T)) =
      Submodule.span K (C.col '' (T : Set ι)) ⊔ LinearMap.ker π := by
    rw [image_cfgVec, Submodule.span_union, hker, sup_comm]
  have hmapV : (Submodule.span K (C.col '' (T : Set ι)) ⊔ LinearMap.ker π).map π =
      (Submodule.span K (C.col '' (T : Set ι))).map π := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact sup_le (Submodule.le_comap_map π _) (LinearMap.ker_le_comap π)
    · exact Submodule.map_mono le_sup_left
  have himg : π '' (C.col '' (T : Set ι)) =
      Set.range (C.submatrix ((↑) : ↥Sᶜ → ι) ((↑) : ↥T → ι)).col := by
    ext v
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨⟨j, hj⟩, funext fun i => (hπv (C.col j) i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨C.col j, ⟨j, j.2, rfl⟩, funext fun i => hπv _ i⟩
  have hle : LinearMap.ker π ≤ Submodule.span K (C.col '' (T : Set ι)) ⊔ LinearMap.ker π :=
    le_sup_right
  have key := finrank_map_add_finrank_inf_ker π
    (Submodule.span K (C.col '' (T : Set ι)) ⊔ LinearMap.ker π)
  rw [inf_of_le_right hle, hmapV, Submodule.map_span, himg,
    ← Matrix.rank_eq_finrank_span_cols] at key
  unfold cfgRank
  rw [hV]
  omega

theorem rank_submatrix_cols_of_isUnit {C : Matrix ι ι K} (hC : IsUnit C) (T : Finset ι) :
    (C.submatrix id ((↑) : ↥T → ι)).rank = T.card := by
  have hli : LinearIndependent K (C.submatrix id ((↑) : ↥T → ι)).col :=
    (Matrix.linearIndependent_cols_of_isUnit hC).comp _ Subtype.val_injective
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_coe]

theorem cfgRank_empty_right (C : Matrix ι ι K) (S : Finset ι) : cfgRank C S ∅ = S.card := by
  rw [cfgRank_eq]
  have h := Matrix.rank_le_card_width
    (C.submatrix ((↑) : ↥Sᶜ → ι) ((↑) : ↥(∅ : Finset ι) → ι))
  rw [Fintype.card_coe, Finset.card_empty] at h
  omega

theorem cfgRank_univ_left (C : Matrix ι ι K) (T : Finset ι) :
    cfgRank C univ T = Fintype.card ι := by
  rw [cfgRank_eq, Finset.card_univ]
  have h := Matrix.rank_le_card_height
    (C.submatrix ((↑) : ↥(univ : Finset ι)ᶜ → ι) ((↑) : ↥T → ι))
  have h0 : (univ : Finset ι)ᶜ.card = 0 := by rw [Finset.compl_univ, Finset.card_empty]
  rw [Fintype.card_coe, h0] at h
  omega

theorem cfgRank_empty_left {C : Matrix ι ι K} (hC : IsUnit C) (T : Finset ι) :
    cfgRank C ∅ T = T.card := by
  rw [cfgRank_eq, Finset.card_empty, zero_add]
  have e : C.submatrix ((↑) : ↥(∅ : Finset ι)ᶜ → ι) ((↑) : ↥T → ι) =
      (C.submatrix id ((↑) : ↥T → ι)).submatrix
        (Equiv.subtypeUnivEquiv fun x => Finset.mem_compl.mpr (Finset.notMem_empty x))
        (Equiv.refl _) := rfl
  rw [e, Matrix.rank_submatrix, rank_submatrix_cols_of_isUnit hC]

theorem cfgRank_inv {C : Matrix ι ι K} (hC : IsUnit C) (S T : Finset ι) :
    cfgRank C S T = cfgRank C⁻¹ T S := by
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hinj : Function.Injective (C⁻¹).mulVecLin := by
    intro v w h
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h
    have h' := congrArg (fun u => C *ᵥ u) h
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hdet, Matrix.one_mulVec] at h'
    exact h'
  have h1 : ∀ x : ι, (C⁻¹).mulVecLin (Pi.single x 1) = (C⁻¹).col x := fun x => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  have h2 : ∀ y : ι, (C⁻¹).mulVecLin (C.col y) = Pi.single y 1 := fun y => by
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one C y, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul C hdet, Matrix.one_mulVec]
  have himg : (C⁻¹).mulVecLin '' (cfgVec C '' ↑(S.disjSum T)) =
      cfgVec C⁻¹ '' ↑(T.disjSum S) := by
    rw [image_cfgVec, image_cfgVec, Set.image_union, Set.image_image, Set.image_image,
      Set.union_comm]
    simp only [h1, h2]
  unfold cfgRank
  rw [← himg, ← Submodule.map_span]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)

theorem cfgRank_submatrix {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (C : Matrix ι ι K)
    (e : ι' ≃ ι) (S T : Finset ι') :
    cfgRank (C.submatrix e e) S T = cfgRank C (S.map e.toEmbedding) (T.map e.toEmbedding) := by
  rw [cfgRank_eq, cfgRank_eq, Finset.card_map]
  congr 1
  have h : (C.submatrix e e).submatrix ((↑) : ↥Sᶜ → ι') ((↑) : ↥T → ι') =
      (C.submatrix ((↑) : ↥(S.map e.toEmbedding)ᶜ → ι) ((↑) : ↥(T.map e.toEmbedding) → ι)).submatrix
        (e.subtypeEquiv fun _ => by simp) (e.subtypeEquiv fun _ => by simp) := by
    ext i j
    rfl
  rw [h, Matrix.rank_submatrix]

end Configuration

end B0061
