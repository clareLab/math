module

public import B0194.Rank.Blocks

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {G : Type*} [Group G]

theorem vnRank_eq_vnDim_range {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank A = vnDim (convolveCLM A).range := by
  rw [vnRank_eq_vnDim, opRange_eq_range]

theorem vnRank_add_vnDim_ker {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank A + vnDim (convolveCLM A).ker = n := by
  rw [vnRank_eq_vnDim_range, vnDim_range_add_vnDim_ker _ (convolveCLM_commutes A),
    Fintype.card_fin]

theorem vnRank_nonneg {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) : 0 ≤ vnRank A := by
  rw [vnRank_eq_vnDim_range]
  exact vnDim_nonneg _

theorem convolveCLM_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (x : L2 (κ × G)) :
    convolveCLM (0 : Matrix ι κ (MonoidAlgebra ℂ G)) x = 0 :=
  lp.ext (by rw [convolveCLM_apply, convolve_zero_matrix]; rfl)

theorem vnRank_zero (m n : ℕ) : vnRank (0 : Mat (MonoidAlgebra ℂ G) m n) = 0 := by
  rw [vnRank_eq_vnDim_range]
  have h : (convolveCLM (0 : Mat (MonoidAlgebra ℂ G) m n)).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_bot ℂ).2 (convolveCLM_zero x)
  rw [h, vnDim_bot]

theorem vnRank_one : vnRank (1 : Mat (MonoidAlgebra ℂ G) 1 1) = 1 := by
  rw [vnRank_eq_vnDim_range]
  have h : (convolveCLM (1 : Mat (MonoidAlgebra ℂ G) 1 1)).range = ⊤ := by
    rw [eq_top_iff]
    intro v _
    exact ⟨v, lp.ext ((convolveCLM_apply 1 v).trans (convolve_one _))⟩
  rw [h, vnDim_top, Fintype.card_fin, Nat.cast_one]

theorem vnRank_mul_le_left {l m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) l m)
    (B : Mat (MonoidAlgebra ℂ G) m n) : vnRank (A * B) ≤ vnRank A := by
  rw [vnRank_eq_vnDim_range, vnRank_eq_vnDim_range, convolveCLM_mul]
  refine vnDim_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨convolveCLM B x, rfl⟩

theorem vnRank_mul_le_right {l m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) l m)
    (B : Mat (MonoidAlgebra ℂ G) m n) : vnRank (A * B) ≤ vnRank B := by
  have h1 := vnRank_add_vnDim_ker (A * B)
  have h2 := vnRank_add_vnDim_ker B
  have h3 : vnDim (convolveCLM B).ker ≤ vnDim (convolveCLM (A * B)).ker := by
    refine vnDim_mono fun x hx => ?_
    rw [LinearMap.mem_ker] at hx ⊢
    rw [convolveCLM_mul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.coe_coe] at hx
    rw [hx, map_zero]
  linarith

omit [Group G] in
theorem orthogonal_extendLeft_extendRight {m s : ℕ} (X : Submodule ℂ (L2 (Fin m × G)))
    (Y : Submodule ℂ (L2 (Fin s × G))) :
    X.map (extendLeft (G := G) m s : L2 (Fin m × G) →ₗ[ℂ] L2 (Fin (m + s) × G)) ≤
      (Y.map (extendRight (G := G) m s : L2 (Fin s × G) →ₗ[ℂ] L2 (Fin (m + s) × G)))ᗮ := by
  rintro _ ⟨a, _, rfl⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨b, _, rfl⟩
  change ⟪extendRight m s b, extendLeft m s a⟫_ℂ = 0
  rw [extendLeft, inner_coordinateExtend_right]
  change ⟪restrictLeft m s (extendRight m s b), a⟫_ℂ = 0
  rw [restrictLeft_extendRight, inner_zero_left]

theorem vnRank_directSum {m n s t : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n)
    (B : Mat (MonoidAlgebra ℂ G) s t) : vnRank (directSum A B) = vnRank A + vnRank B := by
  have hD : directSum A B = upperTriangular A 0 B := rfl
  have hrange : (convolveCLM (directSum A B)).range =
      (convolveCLM A).range.map
          (extendLeft (G := G) m s : L2 (Fin m × G) →ₗ[ℂ] L2 (Fin (m + s) × G)) ⊔
        (convolveCLM B).range.map
          (extendRight (G := G) m s : L2 (Fin s × G) →ₗ[ℂ] L2 (Fin (m + s) × G)) := by
    rw [hD]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change convolveCLM (upperTriangular A 0 B) x ∈ _
      rw [convolveCLM_upperTriangular, convolveCLM_zero, map_zero, add_zero]
      exact Submodule.add_mem_sup ⟨_, ⟨restrictLeft n t x, rfl⟩, rfl⟩
        ⟨_, ⟨restrictRight n t x, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨extendLeft n t u, ?_⟩
        change convolveCLM (upperTriangular A 0 B) (extendLeft n t u) = _
        rw [convolveCLM_upperTriangular, restrictLeft_extendLeft, restrictRight_extendLeft,
          convolveCLM_zero, map_zero, map_zero, map_zero, add_zero, add_zero]
        rfl
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨extendRight n t u, ?_⟩
        change convolveCLM (upperTriangular A 0 B) (extendRight n t u) = _
        rw [convolveCLM_upperTriangular, restrictLeft_extendRight, restrictRight_extendRight,
          convolveCLM_zero, map_zero, map_zero, zero_add, zero_add]
        rfl
  have h1 : vnDim ((convolveCLM A).range.map
      (extendLeft (G := G) m s : L2 (Fin m × G) →ₗ[ℂ] L2 (Fin (m + s) × G))) =
      vnDim (convolveCLM A).range :=
    vnDim_map_coordinateExtend _ _ _
  have h2 : vnDim ((convolveCLM B).range.map
      (extendRight (G := G) m s : L2 (Fin s × G) →ₗ[ℂ] L2 (Fin (m + s) × G))) =
      vnDim (convolveCLM B).range :=
    vnDim_map_coordinateExtend _ _ _
  rw [vnRank_eq_vnDim_range, vnRank_eq_vnDim_range, vnRank_eq_vnDim_range, hrange,
    vnDim_sup (orthogonal_extendLeft_extendRight _ _), h1, h2]

theorem vnRank_le_upperTriangular {m n s t : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n)
    (C : Mat (MonoidAlgebra ℂ G) m t) (B : Mat (MonoidAlgebra ℂ G) s t) :
    vnRank A + vnRank B ≤ vnRank (upperTriangular A C B) := by
  set U := convolveCLM (upperTriangular A C B) with hU
  set V := U.range.topologicalClosure with hV
  have hVinv : ∀ (h : G) (v : L2 (Fin (m + s) × G)), v ∈ V → rightTranslate h v ∈ V :=
    fun h v hv => mem_closure_of_invariant (range_invariant (convolveCLM_commutes _)) h hv
  set T := (restrictRight (G := G) m s).comp V.starProjection with hTdef
  have hT : CommutesWithRightTranslations T :=
    (coordinateRestrict_commutes _ _).comp (starProjection_commutes V hVinv)
  have hrn := vnDim_range_add_vnDim_ker T hT
  rw [Fintype.card_fin] at hrn
  have hB : (convolveCLM B).range ≤ T.range := by
    rintro _ ⟨u, rfl⟩
    refine ⟨U (extendRight n t u), ?_⟩
    have hmem : U (extendRight n t u) ∈ V := U.range.le_topologicalClosure ⟨_, rfl⟩
    change restrictRight m s (V.starProjection (U (extendRight n t u))) = convolveCLM B u
    rw [Submodule.starProjection_eq_self_iff.2 hmem, hU, convolveCLM_upperTriangular,
      restrictLeft_extendRight, restrictRight_extendRight, map_add, map_add,
      restrictRight_extendLeft, restrictRight_extendLeft, restrictRight_extendRight, zero_add,
      zero_add]
  have hAV : (convolveCLM A).range.map
      (extendLeft (G := G) m s : L2 (Fin m × G) →ₗ[ℂ] L2 (Fin (m + s) × G)) ≤ V := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine U.range.le_topologicalClosure ⟨extendLeft n t u, ?_⟩
    change convolveCLM (upperTriangular A C B) (extendLeft n t u) = _
    rw [convolveCLM_upperTriangular, restrictLeft_extendLeft, restrictRight_extendLeft,
      map_zero, map_zero, map_zero, map_zero, add_zero, add_zero]
    rfl
  have hker : Vᗮ ⊔ (convolveCLM A).range.map
      (extendLeft (G := G) m s : L2 (Fin m × G) →ₗ[ℂ] L2 (Fin (m + s) × G)) ≤ T.ker := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [LinearMap.mem_ker]
      change restrictRight m s (V.starProjection x) = 0
      rw [(Submodule.starProjection_apply_eq_zero_iff V).2 hx, map_zero]
    · have hxV := hAV hx
      obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
      rw [LinearMap.mem_ker]
      change restrictRight m s (V.starProjection (extendLeft m s (convolveCLM A u))) = 0
      have hxV' : extendLeft m s (convolveCLM A u) ∈ V := hxV
      rw [Submodule.starProjection_eq_self_iff.2 hxV', restrictRight_extendLeft]
  have h1 := vnDim_mono hker
  have h2 := vnDim_mono hB
  have h3 := vnDim_sup (Submodule.orthogonal_le hAV)
  have h4 := vnDim_orthogonal V
  have h5 : vnDim ((convolveCLM A).range.map
      (extendLeft (G := G) m s : L2 (Fin m × G) →ₗ[ℂ] L2 (Fin (m + s) × G))) =
      vnDim (convolveCLM A).range :=
    vnDim_map_coordinateExtend _ _ _
  have h6 : vnDim V = vnDim U.range := vnDim_closure _
  rw [Fintype.card_fin] at h4
  rw [vnRank_eq_vnDim_range, vnRank_eq_vnDim_range, vnRank_eq_vnDim_range]
  push_cast at hrn h4
  linarith

def vnRankSylvester (G : Type*) [Group G] : SylvesterRank (MonoidAlgebra ℂ G) where
  rank A := vnRank A
  rank_nonneg A := vnRank_nonneg A
  rank_zero m n := vnRank_zero m n
  rank_one := vnRank_one
  rank_mul_le_left A B := vnRank_mul_le_left A B
  rank_mul_le_right A B := vnRank_mul_le_right A B
  rank_directSum A B := vnRank_directSum A B
  le_rank_upperTriangular A C B := vnRank_le_upperTriangular A C B

section Subfield

variable (k : Subfield ℂ)

def toComplexHom (G : Type*) [Group G] : MonoidAlgebra k G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G k.subtype

theorem map_toComplex {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    A.map (toComplex k) = A.map (toComplexHom k G) :=
  rfl

theorem tau_eq {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    tau k A = vnRank (A.map (toComplexHom k G)) :=
  rfl

theorem directSum_map {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    {m n s t : ℕ} (A : Mat R m n) (B : Mat R s t) :
    (directSum A B).map f = directSum (A.map f) (B.map f) := by
  rw [directSum, directSum, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ hf,
    Matrix.map_zero _ hf]

theorem upperTriangular_map {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t) (B : Mat R s t) :
    (upperTriangular A C B).map f = upperTriangular (A.map f) (C.map f) (B.map f) := by
  rw [upperTriangular, upperTriangular, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ hf]

def tauSylvester (G : Type*) [Group G] : SylvesterRank (MonoidAlgebra k G) where
  rank A := tau k A
  rank_nonneg A := vnRank_nonneg _
  rank_zero m n := by
    rw [tau_eq, Matrix.map_zero _ (map_zero _), vnRank_zero]
  rank_one := by
    rw [tau_eq, Matrix.map_one _ (map_zero _) (map_one _), vnRank_one]
  rank_mul_le_left A B := by
    rw [tau_eq, tau_eq, Matrix.map_mul]
    exact vnRank_mul_le_left _ _
  rank_mul_le_right A B := by
    rw [tau_eq, tau_eq, Matrix.map_mul]
    exact vnRank_mul_le_right _ _
  rank_directSum A B := by
    rw [tau_eq, tau_eq, tau_eq, directSum_map _ (map_zero _), vnRank_directSum]
  le_rank_upperTriangular A C B := by
    rw [tau_eq, tau_eq, tau_eq, upperTriangular_map _ (map_zero _)]
    exact vnRank_le_upperTriangular _ _ _

end Subfield

end B0194
