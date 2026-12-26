module

public import B0061.Configuration.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace B0061

open Finset Matrix
open scoped Kronecker

section Block

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

private def blkLin (j : ι) : (κ → K) →ₗ[K] (ι × κ → K) where
  toFun w p := if p.1 = j then w p.2 else 0
  map_add' w w' := by
    funext p
    by_cases h : p.1 = j <;> simp [h]
  map_smul' c w := by
    funext p
    by_cases h : p.1 = j <;> simp [h]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem blkLin_apply (j : ι) (w : κ → K) (p : ι × κ) :
    blkLin j w p = if p.1 = j then w p.2 else 0 := rfl

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem blkLin_injective (j : ι) : Function.Injective (blkLin (κ := κ) (K := K) j) := by
  intro w w' h
  funext y
  have h' := congrFun h (j, y)
  simpa [blkLin_apply] using h'

omit [Fintype ι] [Fintype κ] in
private theorem blkLin_single (i : ι) (x : κ) :
    blkLin i (Pi.single x (1 : K)) = Pi.single (i, x) 1 := by
  ext ⟨i', y⟩
  simp only [blkLin_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : i' = i <;> by_cases h2 : y = x <;> simp [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
private theorem biUnion_union_distrib {β : Type*} (J : Finset ι) (f g : ι → Set β) :
    (⋃ j ∈ J, f j) ∪ (⋃ j ∈ J, g j) = ⋃ j ∈ J, (f j ∪ g j) := by
  ext v
  simp only [Set.mem_union, Set.mem_iUnion₂]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, hj, Or.inl h⟩
    · exact ⟨j, hj, Or.inr h⟩
  · rintro ⟨j, hj, h | h⟩
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, h⟩

omit [DecidableEq κ] in
private theorem finrank_span_biUnion_blk (s : ι → Set (κ → K)) (J : Finset ι) :
    Module.finrank K (Submodule.span K (⋃ j ∈ J, blkLin j '' s j)) =
      ∑ j ∈ J, Module.finrank K (Submodule.span K (s j)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j₀ J hj ih =>
    rw [Finset.set_biUnion_insert, Submodule.span_union, Finset.sum_insert hj, ← ih]
    have hfA : Module.finrank K (Submodule.span K (blkLin j₀ '' s j₀)) =
        Module.finrank K (Submodule.span K (s j₀)) := by
      rw [← Submodule.map_span]
      exact (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective _ (blkLin_injective j₀) _)).symm
    have hA' : Submodule.span K (blkLin j₀ '' s j₀) ≤
        Submodule.pi {p : ι × κ | p.1 ≠ j₀} (fun _ => ⊥) := by
      rw [Submodule.span_le]
      rintro _ ⟨w, _, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_pi]
      intro p hp
      rw [Submodule.mem_bot, blkLin_apply, ite_eq_right hp]
    have hB' : Submodule.span K (⋃ j ∈ J, blkLin j '' s j) ≤
        Submodule.pi {p : ι × κ | p.1 ∉ J} (fun _ => ⊥) := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨j, hj', w, _, rfl⟩ := Set.mem_iUnion₂.mp hv
      rw [SetLike.mem_coe, Submodule.mem_pi]
      intro p hp
      rw [Submodule.mem_bot, blkLin_apply, ite_eq_right fun h : p.1 = j => hp (h ▸ hj')]
    have hdisj : Submodule.span K (blkLin j₀ '' s j₀) ⊓
        Submodule.span K (⋃ j ∈ J, blkLin j '' s j) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have h1 := Submodule.mem_pi.mp (hA' (Submodule.mem_inf.mp hv).1)
      have h2 := Submodule.mem_pi.mp (hB' (Submodule.mem_inf.mp hv).2)
      rw [Submodule.mem_bot]
      funext p
      by_cases hp : p.1 = j₀
      · exact (Submodule.mem_bot K).mp (h2 p (show p.1 ∉ J from hp ▸ hj))
      · exact (Submodule.mem_bot K).mp (h1 p hp)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (blkLin j₀ '' s j₀))
      (Submodule.span K (⋃ j ∈ J, blkLin j '' s j))
    rw [hdisj, finrank_bot, add_zero, hfA] at h3
    exact h3

private theorem mem_span_single {α : Type*} [Fintype α] [DecidableEq α] {A : Finset α}
    {v : α → K} (h : ∀ p, p ∉ A → v p = 0) :
    v ∈ Submodule.span K ((fun p => (Pi.single p 1 : α → K)) '' ↑A) := by
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p ∈ A
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · rw [h p hp, zero_smul]
    exact Submodule.zero_mem _

private theorem kron_inv_one_injective {P : Matrix ι ι K} (hP : IsUnit P) :
    Function.Injective (P⁻¹ ⊗ₖ (1 : Matrix κ κ K)).mulVecLin := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  intro v w h
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h
  have h' := congrArg (fun u => (P ⊗ₖ (1 : Matrix κ κ K)) *ᵥ u) h
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv P hdet,
    Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mulVec] at h'
  exact h'

private theorem kron_inv_one_col_kron {P : Matrix ι ι K} (hP : IsUnit P) (Q : Matrix κ κ K)
    (j : ι) (y : κ) :
    (P⁻¹ ⊗ₖ (1 : Matrix κ κ K)).mulVecLin ((P ⊗ₖ Q).col (j, y)) = blkLin j (Q.col y) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul,
    Matrix.mulVec_single_one]
  ext ⟨i, x⟩
  rw [blkLin_apply]
  show (1 : Matrix ι ι K) i j * Q x y = if i = j then Q x y else 0
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem map_span_single_prod {P : Matrix ι ι K} (hP : IsUnit P) (S' : Finset κ) :
    (Submodule.span K ((fun p => (Pi.single p 1 : ι × κ → K)) ''
        ↑((univ : Finset ι) ×ˢ S'))).map (P⁻¹ ⊗ₖ (1 : Matrix κ κ K)).mulVecLin =
      Submodule.span K ((fun p => (Pi.single p 1 : ι × κ → K)) ''
        ↑((univ : Finset ι) ×ˢ S')) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    refine mem_span_single fun q hq => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    show P⁻¹ q.1 p.1 * (1 : Matrix κ κ K) q.2 p.2 = 0
    have hp2 : p.2 ∈ S' := (Finset.mem_product.mp hp).2
    have hq2 : q.2 ∉ S' := fun h => hq (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Matrix.one_apply, ite_eq_right (fun h : q.2 = p.2 => hq2 (h ▸ hp2)), mul_zero]
  · exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (kron_inv_one_injective hP) _)).symm

omit [Fintype κ] in
private theorem image_single_prod (S' : Finset κ) :
    (fun p => (Pi.single p 1 : ι × κ → K)) '' ↑((univ : Finset ι) ×ˢ S') =
      ⋃ j ∈ (univ : Finset ι), blkLin j '' ((fun x => (Pi.single x 1 : κ → K)) '' ↑S') := by
  ext v
  constructor
  · rintro ⟨⟨i, x⟩, hx, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, Pi.single x 1,
      ⟨x, (Finset.mem_product.mp hx).2, rfl⟩, blkLin_single i x⟩
  · intro hv
    obtain ⟨j, _, w, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨(j, x), Finset.mem_product.mpr ⟨Finset.mem_univ j, hx⟩, (blkLin_single j x).symm⟩

private theorem image_kron_col {P : Matrix ι ι K} (hP : IsUnit P) (Q : Matrix κ κ K)
    (T : Finset (ι × κ)) :
    (P⁻¹ ⊗ₖ (1 : Matrix κ κ K)).mulVecLin '' ((P ⊗ₖ Q).col '' ↑T) =
      ⋃ j ∈ (univ : Finset ι), blkLin j '' (Q.col '' ↑(rowSlice T j)) := by
  ext v
  constructor
  · rintro ⟨_, ⟨⟨j, y⟩, hp, rfl⟩, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, Q.col y, ⟨y, mem_rowSlice.mpr hp, rfl⟩,
      (kron_inv_one_col_kron hP Q j y).symm⟩
  · intro hv
    obtain ⟨j, _, w, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨(P ⊗ₖ Q).col (j, y), ⟨(j, y), mem_rowSlice.mp hy, rfl⟩,
      kron_inv_one_col_kron hP Q j y⟩

private theorem map_span_cfgVec_kron {P : Matrix ι ι K} (hP : IsUnit P) (Q : Matrix κ κ K)
    (S' : Finset κ) (T : Finset (ι × κ)) :
    (Submodule.span K (cfgVec (P ⊗ₖ Q) '' ↑(((univ : Finset ι) ×ˢ S').disjSum T))).map
        (P⁻¹ ⊗ₖ (1 : Matrix κ κ K)).mulVecLin =
      Submodule.span K (⋃ j ∈ (univ : Finset ι),
        blkLin j '' (cfgVec Q '' ↑(S'.disjSum (rowSlice T j)))) := by
  rw [image_cfgVec, Submodule.span_union, Submodule.map_sup, map_span_single_prod hP,
    Submodule.map_span, image_kron_col hP, image_single_prod, ← Submodule.span_union,
    biUnion_union_distrib]
  simp only [image_cfgVec, Set.image_union]

theorem cfgRank_kron_univ_left {P : Matrix ι ι K} (hP : IsUnit P) (Q : Matrix κ κ K)
    (S' : Finset κ) (T : Finset (ι × κ)) :
    cfgRank (P ⊗ₖ Q) ((univ : Finset ι) ×ˢ S') T = ∑ i, cfgRank Q S' (rowSlice T i) := by
  unfold cfgRank
  rw [LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (kron_inv_one_injective (κ := κ) hP) _),
    map_span_cfgVec_kron hP, finrank_span_biUnion_blk]

theorem cfgRank_kron_rows {P : Matrix ι ι K} (hP : IsUnit P) {Q : Matrix κ κ K} (hQ : IsUnit Q)
    (S : Finset (ι × κ)) (T' : Finset κ) :
    cfgRank (P ⊗ₖ Q) S ((univ : Finset ι) ×ˢ T') = ∑ i, cfgRank Q (rowSlice S i) T' := by
  rw [cfgRank_inv (Matrix.IsUnit.kronecker hP hQ), Matrix.inv_kronecker,
    cfgRank_kron_univ_left (Matrix.isUnit_nonsing_inv_iff.mpr hP)]
  exact Finset.sum_congr rfl fun i _ => (cfgRank_inv hQ _ _).symm

theorem cfgRank_kron_block {P : Matrix ι ι K} (hP : IsUnit P) (Q : Matrix κ κ K) (x : κ)
    (S' : Finset κ) (T : Finset (ι × κ)) (Y : Finset ι) :
    ((P⁻¹).submatrix
        ((↑) : ↥(univ.filter fun j => cfgRank Q (insert x S') (rowSlice T j) =
          cfgRank Q S' (rowSlice T j) + 1) → ι) ((↑) : ↥Y → ι)).rank +
      cfgRank (P ⊗ₖ Q) ((univ : Finset ι) ×ˢ S') T ≤
    cfgRank (P ⊗ₖ Q) ((univ : Finset ι) ×ˢ S' ∪ Y ×ˢ {x}) T := by
  obtain ⟨G, hG⟩ : ∃ G : Finset ι, G = univ.filter fun j =>
      cfgRank Q (insert x S') (rowSlice T j) = cfgRank Q S' (rowSlice T j) + 1 := ⟨_, rfl⟩
  rw [← hG]
  have hGmem : ∀ j ∈ G, (Pi.single x 1 : κ → K) ∉
      Submodule.span K (cfgVec Q '' ↑(S'.disjSum (rowSlice T j))) := fun j hj => by
    rw [hG, Finset.mem_filter] at hj
    exact (cfgRank_insert_left_eq_iff Q x S' (rowSlice T j)).mp hj.2
  have hℓ : ∀ j : ↥G, ∃ ℓ : (κ → K) →ₗ[K] K, ℓ (Pi.single x 1) = 1 ∧
      Submodule.span K (cfgVec Q '' ↑(S'.disjSum (rowSlice T j))) ≤ LinearMap.ker ℓ := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem (hGmem j j.2)
    refine ⟨(f (Pi.single x 1))⁻¹ • f, ?_, fun w hw => ?_⟩
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf1]
    · rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.mem_ker.mp (hf2 hw), smul_zero]
  choose ℓ hℓ1 hℓ2 using hℓ
  let π : (ι × κ → K) →ₗ[K] (↥G → K) :=
    LinearMap.pi fun j : ↥G => (ℓ j).comp (LinearMap.funLeft K K (fun y : κ => ((j : ι), y)))
  have hπ : ∀ (v : ι × κ → K) (j : ↥G), π v j = ℓ j (fun y => v ((j : ι), y)) := fun _ _ => rfl
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (ι × κ → K),
      W = Submodule.span K (cfgVec (P ⊗ₖ Q) '' ↑(((univ : Finset ι) ×ˢ S').disjSum T)) :=
    ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Submodule K (ι × κ → K),
      U = Submodule.span K ((fun p => (Pi.single p 1 : ι × κ → K)) '' ↑(Y ×ˢ {x})) :=
    ⟨_, rfl⟩
  have hsplit : Submodule.span K
      (cfgVec (P ⊗ₖ Q) '' ↑(((univ : Finset ι) ×ˢ S' ∪ Y ×ˢ {x}).disjSum T)) = W ⊔ U := by
    rw [hW, hU, image_cfgVec, image_cfgVec, Finset.coe_union, Set.image_union,
      ← Submodule.span_union]
    congr 1
    exact Set.union_right_comm _ _ _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ι × κ → K) →ₗ[K] (ι × κ → K),
      Φ = (P⁻¹ ⊗ₖ (1 : Matrix κ κ K)).mulVecLin := ⟨_, rfl⟩
  have hinj : Function.Injective Φ := by
    rw [hΦ]
    exact kron_inv_one_injective hP
  have hA : W.map Φ ≤ LinearMap.ker π := by
    rw [hW, hΦ, map_span_cfgVec_kron hP, Submodule.span_le]
    intro v hv
    obtain ⟨j', _, w, hw, rfl⟩ := Set.mem_iUnion₂.mp hv
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext j
    rw [hπ, Pi.zero_apply]
    by_cases hjj : (j : ι) = j'
    · subst hjj
      have e : (fun y => blkLin (j : ι) w ((j : ι), y)) = w := by
        funext y
        rw [blkLin_apply, ite_eq_left rfl]
      rw [e]
      exact LinearMap.mem_ker.mp (hℓ2 j (Submodule.subset_span hw))
    · have e : (fun y => blkLin j' w ((j : ι), y)) = 0 := by
        funext y
        rw [blkLin_apply, ite_eq_right hjj, Pi.zero_apply]
      rw [e, map_zero]
  have key : ∀ i : ι, π (Φ (Pi.single (i, x) 1)) = fun j : ↥G => P⁻¹ (j : ι) i := by
    intro i
    funext j
    have e1 : (fun y => Φ (Pi.single (i, x) 1) ((j : ι), y)) =
        P⁻¹ (j : ι) i • (Pi.single x 1 : κ → K) := by
      funext y
      rw [hΦ, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul]
      show P⁻¹ (j : ι) i * (1 : Matrix κ κ K) y x = P⁻¹ (j : ι) i * (Pi.single x (1 : K) : κ → K) y
      rw [Matrix.one_apply, Pi.single_apply]
    rw [hπ, e1, map_smul, hℓ1 j, smul_eq_mul, mul_one]
  have himg : π '' (Φ '' ((fun p => (Pi.single p 1 : ι × κ → K)) '' ↑(Y ×ˢ {x}))) =
      Set.range ((P⁻¹).submatrix ((↑) : ↥G → ι) ((↑) : ↥Y → ι)).col := by
    ext v
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨i, y⟩, hp, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨hi, hy⟩ := Finset.mem_product.mp hp
      obtain rfl : y = x := Finset.mem_singleton.mp hy
      exact ⟨⟨i, hi⟩, (key i).symm⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨Φ (Pi.single (i, x) 1), ⟨Pi.single (i, x) 1,
        ⟨(i, x), Finset.mem_product.mpr ⟨hi, Finset.mem_singleton_self x⟩, rfl⟩, rfl⟩, key i⟩
  have hrk : ((P⁻¹).submatrix ((↑) : ↥G → ι) ((↑) : ↥Y → ι)).rank =
      Module.finrank K ((U.map Φ).map π) := by
    rw [Matrix.rank_eq_finrank_span_cols, hU, Submodule.map_span, Submodule.map_span, himg]
  unfold cfgRank
  rw [hsplit, ← hW]
  calc ((P⁻¹).submatrix ((↑) : ↥G → ι) ((↑) : ↥Y → ι)).rank + Module.finrank K W
      = Module.finrank K (W.map Φ) + Module.finrank K ((U.map Φ).map π) := by
        rw [hrk, add_comm, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W)]
    _ ≤ Module.finrank K ↥(W.map Φ ⊔ U.map Φ) := finrank_add_finrank_map_le _ _ π hA
    _ = Module.finrank K ↥(W ⊔ U) := by
        rw [← Submodule.map_sup]
        exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

end Block

end B0061
