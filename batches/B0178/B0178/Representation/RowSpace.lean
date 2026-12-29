module

public import B0178.Representation.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Preorder.Finite

@[expose] public section

noncomputable section

namespace B0178

open Module Submodule

variable {K : Type} [Field K] {α : Type} [Fintype α] [DecidableEq α]

theorem mem_orthogonal_span {β : Type} [Fintype β] [DecidableEq β] {S : Set (β → K)}
    {c : β → K} : c ∈ orthogonal (span K S) ↔ ∀ x ∈ S, c ⬝ᵥ x = 0 := by
  rw [mem_orthogonal]
  refine ⟨fun h x hx => h x (subset_span hx), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
  | smul a x _ hx => simp [dotProduct_smul, hx]

def rowSpace {m : ℕ} (v : α → Fin m → K) : Submodule K (α → K) :=
  LinearMap.range (Matrix.of v).mulVecLin

omit [Fintype α] [DecidableEq α] in
theorem mulVecLin_of_apply {m : ℕ} (v : α → Fin m → K) (c : Fin m → K) (e : α) :
    (Matrix.of v).mulVecLin c e = c ⬝ᵥ v e := by
  simp [Matrix.mulVec, dotProduct_comm]

omit [Fintype α] [DecidableEq α] in
theorem ker_mulVecLin_of {m : ℕ} (v : α → Fin m → K) :
    LinearMap.ker (Matrix.of v).mulVecLin = orthogonal (span K (Set.range v)) := by
  ext c
  rw [LinearMap.mem_ker, mem_orthogonal_span]
  constructor
  · rintro h _ ⟨e, rfl⟩
    rw [← mulVecLin_of_apply, h, Pi.zero_apply]
  · intro h
    funext e
    rw [mulVecLin_of_apply, Pi.zero_apply]
    exact h _ ⟨e, rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem finrank_rowSpace {m : ℕ} (v : α → Fin m → K) :
    finrank K (rowSpace v) = finrank K (span K (Set.range v)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.of v).mulVecLin
  have h2 := finrank_orthogonal_add_finrank (span K (Set.range v))
  rw [ker_mulVecLin_of] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
  rw [rowSpace]
  omega

omit [Fintype α] [DecidableEq α] in
theorem injective_restrictTo_rowSpace_iff {m : ℕ} (v : α → Fin m → K) (B : Set α) :
    Function.Injective (restrictTo (rowSpace v) B) ↔
      span K (v '' B) = span K (Set.range v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h
    refine le_antisymm (span_mono (Set.image_subset_range v B)) (span_le.2 ?_)
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, ← orthogonal_orthogonal (span K (v '' B)), mem_orthogonal]
    intro c hc
    have hw := h ⟨(Matrix.of v).mulVecLin c, c, rfl⟩ (by
      funext b
      simp only [restrictTo, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.funLeft_apply, Pi.zero_apply]
      rw [mulVecLin_of_apply]
      exact mem_orthogonal_span.1 hc _ ⟨b, b.2, rfl⟩)
    have h0 : (Matrix.of v).mulVecLin c e = 0 := congrFun (congrArg Subtype.val hw) e
    rw [mulVecLin_of_apply] at h0
    rw [dotProduct_comm]
    exact h0
  · intro h w hw
    obtain ⟨_, c, rfl⟩ := w
    have hc : c ∈ orthogonal (span K (v '' B)) := by
      rw [mem_orthogonal_span]
      rintro _ ⟨b, hb, rfl⟩
      have := congrFun hw ⟨b, hb⟩
      simp only [restrictTo, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.funLeft_apply, Pi.zero_apply] at this
      rwa [mulVecLin_of_apply] at this
    rw [h, ← ker_mulVecLin_of] at hc
    exact Subtype.ext hc

omit [DecidableEq α] in
theorem bijective_restrictTo_rowSpace_iff {m : ℕ} (v : α → Fin m → K) (B : Set α) :
    Function.Bijective (restrictTo (rowSpace v) B) ↔
      LinearIndependent K (fun i : B => v i) ∧ span K (v '' B) = span K (Set.range v) := by
  classical
  have hr : Set.range (fun i : B => v i) = v '' B := (Set.image_eq_range v B).symm
  rw [linearIndependent_iff_card_eq_finrank_span, ← injective_restrictTo_rowSpace_iff, hr,
    Set.finrank]
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    have h1 := (LinearEquiv.ofBijective _ h).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, finrank_rowSpace,
      ← (injective_restrictTo_rowSpace_iff v B).1 h.1] at h1
    exact h1.symm
  · rintro ⟨hc, hi⟩
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
    rw [Module.finrank_fintype_fun_eq_card, finrank_rowSpace,
      ← (injective_restrictTo_rowSpace_iff v B).1 hi, ← hc]

omit [Fintype α] [DecidableEq α] in
theorem isBase_iff_of_linear {m : ℕ} {M : Matroid α} (hE : M.E = Set.univ)
    {v : α → Fin m → K} (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i))
    (B : Set α) :
    M.IsBase B ↔
      LinearIndependent K (fun i : B => v i) ∧ span K (v '' B) = span K (Set.range v) := by
  constructor
  · intro hB
    have hind : LinearIndepOn K v B := (hv B).1 hB.indep
    refine ⟨hind, le_antisymm (span_mono (Set.image_subset_range v B)) (span_le.2 ?_)⟩
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ B
    · exact subset_span ⟨e, he, rfl⟩
    · by_contra hn
      have hdep := hB.insert_dep ⟨by simp [hE], he⟩
      exact hdep.not_indep ((hv _).2 ((linearIndepOn_insert he).2 ⟨hind, hn⟩))
  · rintro ⟨hind, hspan⟩
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨(hv B).2 hind, fun J hJ hBJ e heJ => ?_⟩
    by_contra heB
    have hJ' : LinearIndepOn K v J := (hv J).1 hJ
    have := ((linearIndepOn_insert heB).1 (hJ'.mono (Set.insert_subset heJ hBJ))).2
    exact this (hspan ▸ subset_span ⟨e, rfl⟩)

omit [DecidableEq α] in
theorem isBase_iff_bijective_restrictTo_rowSpace {m : ℕ} {M : Matroid α}
    (hE : M.E = Set.univ) {v : α → Fin m → K}
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i)) (B : Set α) :
    M.IsBase B ↔ Function.Bijective (restrictTo (rowSpace v) B) := by
  rw [isBase_iff_of_linear hE hv, bijective_restrictTo_rowSpace_iff]

omit [DecidableEq α] in
theorem indep_iff_of_isBase_iff {k : ℕ} {N : Matroid α} {u : α → Fin k → K}
    (hu : ∀ B : Set α, N.IsBase B ↔
      LinearIndependent K (fun i : B => u i) ∧ span K (u '' B) = span K (Set.range u))
    (I : Set α) : N.Indep I ↔ LinearIndependent K (fun i : I => u i) := by
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    exact LinearIndepOn.mono ((hu B).1 hB).1 hIB
  · intro hI
    obtain ⟨J, hJ⟩ := Set.Finite.exists_maximal
      (s := {J : Set α | I ⊆ J ∧ LinearIndepOn K u J}) (Set.toFinite _) ⟨I, subset_rfl, hI⟩
    obtain ⟨⟨hIJ, hJi⟩, hmax⟩ := hJ
    have hB : N.IsBase J := by
      refine (hu J).2 ⟨hJi, le_antisymm (span_mono (Set.image_subset_range u J))
        (span_le.2 ?_)⟩
      rintro _ ⟨e, rfl⟩
      by_cases he : e ∈ J
      · exact subset_span ⟨e, he, rfl⟩
      · by_contra hn
        have hins : insert e J ⊆ J := hmax ⟨hIJ.trans (Set.subset_insert e J),
          (linearIndepOn_insert he).2 ⟨hJi, hn⟩⟩ (Set.subset_insert e J)
        exact he (hins (Set.mem_insert e J))
    exact hB.indep.subset hIJ

omit [DecidableEq α] in
theorem exists_rowSpace_eq_of_finrank (W : Submodule K (α → K)) :
    ∃ u : α → Fin (finrank K W) → K, rowSpace u = W := by
  set b := Module.finBasis K W
  refine ⟨fun e j => (b j : α → K) e, ?_⟩
  have key : ∀ c : Fin (finrank K W) → K,
      (Matrix.of fun e j => (b j : α → K) e).mulVecLin c = ((∑ j, c j • b j : W) : α → K) := by
    intro c
    funext e
    rw [mulVecLin_of_apply]
    simp [dotProduct, Finset.sum_apply]
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    rw [key]
    exact Subtype.mem _
  · intro hw
    refine ⟨fun j => b.repr ⟨w, hw⟩ j, ?_⟩
    rw [key, b.sum_repr]

omit [DecidableEq α] in
theorem exists_rowSpace_eq (W : Submodule K (α → K)) :
    ∃ (k : ℕ) (u : α → Fin k → K), rowSpace u = W :=
  ⟨_, exists_rowSpace_eq_of_finrank W⟩

omit [DecidableEq α] in
theorem exists_linear_of_finrank {m : ℕ} {M : Matroid α} (hE : M.E = Set.univ)
    {v : α → Fin m → K} (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i)) :
    ∃ u : α → Fin (finrank K (rowSpace v)) → K,
      ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => u i) := by
  obtain ⟨u, hu⟩ := exists_rowSpace_eq_of_finrank (rowSpace v)
  refine ⟨u, indep_iff_of_isBase_iff fun B => ?_⟩
  rw [← bijective_restrictTo_rowSpace_iff, hu, isBase_iff_bijective_restrictTo_rowSpace hE hv]

theorem linearCharacteristicSet_subset_dual {M : Matroid α} (hE : M.E = Set.univ) :
    linearCharacteristicSet M ⊆ linearCharacteristicSet M✶ := by
  rintro c ⟨K, _, m, v, rfl, hv⟩
  obtain ⟨k, u, hu⟩ := exists_rowSpace_eq (orthogonal (rowSpace v))
  refine ⟨K, inferInstance, k, u, rfl, indep_iff_of_isBase_iff (fun B => ?_)⟩
  rw [← bijective_restrictTo_rowSpace_iff, hu, Matroid.dual_isBase_iff', hE,
    ← Set.compl_eq_univ_sdiff, isBase_iff_bijective_restrictTo_rowSpace hE hv,
    ← bijective_restrictTo_orthogonal_iff (rowSpace v) Bᶜ, compl_compl]
  simp only [Set.subset_univ, and_true]

theorem linearCharacteristicSet_dual {M : Matroid α} (hE : M.E = Set.univ) :
    linearCharacteristicSet M✶ = linearCharacteristicSet M := by
  refine subset_antisymm ?_ (linearCharacteristicSet_subset_dual hE)
  have := linearCharacteristicSet_subset_dual (M := M✶) (by rw [Matroid.dual_ground, hE])
  rwa [Matroid.dual_dual] at this

end B0178
