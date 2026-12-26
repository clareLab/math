module

public import B0139.Commutant.Graph
public import B0139.Statements.Main

@[expose] public section

namespace B0139

open Module Finset LinearMap Matrix Statements

variable {N h : ℕ}

noncomputable def euclideanEquiv (N : ℕ) : EuclideanSpace ℂ (Fin N) ≃ₗ[ℂ] (Fin N → ℂ) :=
  WithLp.linearEquiv 2 ℂ (Fin N → ℂ)

noncomputable def matrixOperator (M : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  (euclideanEquiv N).symm.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ (euclideanEquiv N).toLinearMap

theorem matrixOperator_apply (M : Matrix (Fin N) (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) :
    euclideanEquiv N (matrixOperator M x) = M *ᵥ euclideanEquiv N x := by
  simp [matrixOperator, Matrix.toLin'_apply]

theorem matrixOperator_mul (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixOperator (A * B) = matrixOperator A ∘ₗ matrixOperator B := by
  refine LinearMap.ext fun x => (euclideanEquiv N).injective ?_
  rw [LinearMap.comp_apply, matrixOperator_apply, matrixOperator_apply, matrixOperator_apply,
    Matrix.mulVec_mulVec]

theorem matrixOperator_sub (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixOperator (A - B) = matrixOperator A - matrixOperator B := by
  refine LinearMap.ext fun x => (euclideanEquiv N).injective ?_
  rw [LinearMap.sub_apply, map_sub, matrixOperator_apply, matrixOperator_apply,
    matrixOperator_apply, Matrix.sub_mulVec]

theorem matrixOperator_one : matrixOperator (1 : Matrix (Fin N) (Fin N) ℂ) = LinearMap.id := by
  refine LinearMap.ext fun x => (euclideanEquiv N).injective ?_
  rw [matrixOperator_apply, Matrix.one_mulVec, LinearMap.id_apply]

theorem matrixOperator_surjective (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) :
    ∃ M, matrixOperator M = T := by
  refine ⟨LinearMap.toMatrix' ((euclideanEquiv N).toLinearMap ∘ₗ T ∘ₗ
    (euclideanEquiv N).symm.toLinearMap), LinearMap.ext fun x => ?_⟩
  simp [matrixOperator]

theorem inner_euclidean (x y : EuclideanSpace ℂ (Fin N)) :
    inner ℂ x y = ∑ i, star (euclideanEquiv N x i) * euclideanEquiv N y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem inner_matrixOperator_unitary {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (x y : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (matrixOperator U x) (matrixOperator U y) = inner ℂ x y := by
  rw [inner_euclidean, inner_euclidean, matrixOperator_apply, matrixOperator_apply]
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  set a := euclideanEquiv N x
  set b := euclideanEquiv N y
  have h2 : star (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = star a ⬝ᵥ b := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, h1, Matrix.vecMul_one]
  simpa [dotProduct] using h2

noncomputable def unitaryIsometry (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (matrixOperator U) (matrixOperator (star U))
      (by rw [← matrixOperator_mul, Matrix.mem_unitaryGroup_iff.1 hU, matrixOperator_one])
      (by rw [← matrixOperator_mul, Matrix.mem_unitaryGroup_iff'.1 hU, matrixOperator_one]))
    (inner_matrixOperator_unitary hU)

theorem unitaryIsometry_toLinearMap (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (unitaryIsometry U hU).toLinearEquiv.toLinearMap = matrixOperator U := rfl

theorem hilbertSchmidtNormSq_matrixOperator (T : Matrix (Fin N) (Fin N) ℂ) :
    hilbertSchmidtNormSq (matrixOperator T) = frobeniusNormSq T := by
  rw [hilbertSchmidtNormSq_eq_sum (EuclideanSpace.basisFun (Fin N) ℂ), frobeniusNormSq,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (matrixOperator_apply T (EuclideanSpace.basisFun (Fin N) ℂ b)) a
  have hb : euclideanEquiv N (EuclideanSpace.basisFun (Fin N) ℂ b) = Pi.single b 1 := by
    ext i
    simp [euclideanEquiv, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hb, Matrix.mulVec_single_one] at h
  rw [show (matrixOperator T (EuclideanSpace.basisFun (Fin N) ℂ b)) a =
    euclideanEquiv N (matrixOperator T (EuclideanSpace.basisFun (Fin N) ℂ b)) a from rfl, h]
  rfl

theorem commutator_unitaryIsometry (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (T : Matrix (Fin N) (Fin N) ℂ) :
    commutator (unitaryIsometry U hU) (matrixOperator T) = matrixOperator (U * T - T * U) := by
  rw [commutator, unitaryIsometry_toLinearMap, matrixOperator_sub, matrixOperator_mul,
    matrixOperator_mul]

theorem finrank_range_matrixOperator (M : Matrix (Fin N) (Fin N) ℂ) :
    finrank ℂ (LinearMap.range (matrixOperator M)) = M.rank := by
  rw [Matrix.rank, matrixOperator, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top,
    LinearEquiv.finrank_map_eq]
  · rfl
  · exact LinearMap.range_eq_top.2 (euclideanEquiv N).surjective

noncomputable def toEuclideanSubspace (W : Submodule ℂ (Fin N → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  W.map (euclideanEquiv N).symm.toLinearMap

theorem toEuclideanSubspace_map_euclideanEquiv (Y : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :
    toEuclideanSubspace (Y.map (euclideanEquiv N).toLinearMap) = Y := by
  rw [toEuclideanSubspace, ← Submodule.map_comp]
  convert Submodule.map_id Y
  ext x
  simp

theorem finrank_toEuclideanSubspace (W : Submodule ℂ (Fin N → ℂ)) :
    finrank ℂ (toEuclideanSubspace W) = finrank ℂ W :=
  LinearEquiv.finrank_map_eq (euclideanEquiv N).symm W

theorem toEuclideanSubspace_inf (W Y : Submodule ℂ (Fin N → ℂ)) :
    toEuclideanSubspace (W ⊓ Y) = toEuclideanSubspace W ⊓ toEuclideanSubspace Y :=
  Submodule.map_inf _ (euclideanEquiv N).symm.injective

theorem subspaceDistance_toEuclideanSubspace (W Y : Submodule ℂ (Fin N → ℂ)) :
    subspaceDistance (toEuclideanSubspace W) (toEuclideanSubspace Y) = subspaceDist W Y := by
  rw [subspaceDistance, subspaceDist, ← toEuclideanSubspace_inf, finrank_toEuclideanSubspace,
    finrank_toEuclideanSubspace, finrank_toEuclideanSubspace]

theorem toEuclideanSubspace_map (M : Matrix (Fin N) (Fin N) ℂ) (W : Submodule ℂ (Fin N → ℂ)) :
    toEuclideanSubspace (W.map (Matrix.toLin' M)) =
      (toEuclideanSubspace W).map (matrixOperator M) := by
  rw [toEuclideanSubspace, toEuclideanSubspace, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

noncomputable def unitaryFamily (U : Fin h → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    Fin h → EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  fun j => unitaryIsometry (U j) (hU j)

theorem unitaryFamily_apply (U : Fin h → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin N) ℂ) (j : Fin h) :
    unitaryFamily U hU j = unitaryIsometry (U j) (hU j) := rfl

theorem isInvariantUnder_iff {U : Fin h → Matrix (Fin N) (Fin N) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin N) ℂ) (Y : Submodule ℂ (Fin N → ℂ)) :
    IsInvariantUnder (unitaryFamily U hU) (toEuclideanSubspace Y) ↔
      IsInvariantSubspace U Y := by
  constructor
  · intro hY j
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hY j ((euclideanEquiv N).symm y) ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hze⟩ := h1
    have h2 : Matrix.toLin' (U j) y = z := by
      apply (euclideanEquiv N).symm.injective
      rw [show (euclideanEquiv N).symm z = _ from hze]
      show _ = matrixOperator (U j) ((euclideanEquiv N).symm y)
      simp [matrixOperator]
    rw [h2]
    exact hz
  · intro hY j v hv
    obtain ⟨y, hy, rfl⟩ := hv
    refine ⟨Matrix.toLin' (U j) y, hY j ⟨y, hy, rfl⟩, ?_⟩
    show _ = matrixOperator (U j) ((euclideanEquiv N).symm y)
    simp [matrixOperator]

theorem commutantRankStability : CommutantRankStability := by
  intro N h U κ hh hκ hU hG
  have hκh : 0 < κ * h := mul_pos hκ (by exact_mod_cast hh)
  have hcomm : ∀ Z : Matrix (Fin N) (Fin N) ℂ, (∀ j, U j * Z = Z * U j) →
      IsCommuting (unitaryFamily U hU) (matrixOperator Z) := by
    intro Z hZ j v
    have e := congrArg matrixOperator (hZ j)
    rw [matrixOperator_mul, matrixOperator_mul] at e
    exact LinearMap.congr_fun e v
  have hcomm' : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      IsCommuting (unitaryFamily U hU) (matrixOperator Z) →
      ∀ j, U j * Z = Z * U j := by
    intro Z hZ j
    have e : matrixOperator (U j * Z) = matrixOperator (Z * U j) := by
      rw [matrixOperator_mul, matrixOperator_mul]
      exact LinearMap.ext fun v => hZ j v
    have hinj : Function.Injective (matrixOperator (N := N)) := by
      intro A B hAB
      have : Matrix.toLin' A = Matrix.toLin' B := by
        refine LinearMap.ext fun x => ?_
        have := LinearMap.congr_fun hAB ((euclideanEquiv N).symm x)
        simpa [matrixOperator] using congrArg (euclideanEquiv N) this
      exact Matrix.toLin'.injective this
    exact hinj e
  have hG' : HasSpectralGap (unitaryFamily U hU) κ := by
    intro T
    obtain ⟨M, rfl⟩ := matrixOperator_surjective T
    obtain ⟨Z, hZ, hle⟩ := hG M
    refine ⟨matrixOperator Z, hcomm Z hZ, ?_⟩
    rw [← matrixOperator_sub, hilbertSchmidtNormSq_matrixOperator]
    simp only [unitaryFamily_apply, commutator_unitaryIsometry, hilbertSchmidtNormSq_matrixOperator]
    exact hle
  have hdef : ∀ W : Submodule ℂ (Fin N → ℂ),
      mapDefect (unitaryFamily U hU) (toEuclideanSubspace W) =
      ∑ j, subspaceDist W (W.map (Matrix.toLin' (U j))) := by
    intro W
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← subspaceDistance_toEuclideanSubspace, toEuclideanSubspace_map]
    rfl
  refine ⟨fun W => ?_, fun X => ?_, fun W hW => ?_⟩
  · obtain ⟨Y, hY, -, hYd⟩ := (invariant_subspace_approximation (unitaryFamily U hU) hh hκ hG' _ ⊤
      (isInvariantUnder_top (unitaryFamily U hU)) rfl (toEuclideanSubspace W) le_top).2
    refine ⟨Y.map (euclideanEquiv N).toLinearMap, ?_, ?_⟩
    · rw [← isInvariantUnder_iff hU, toEuclideanSubspace_map_euclideanEquiv]
      exact hY
    · rw [← subspaceDistance_toEuclideanSubspace, toEuclideanSubspace_map_euclideanEquiv,
        ← hdef, div_mul_eq_mul_div, le_div_iff₀ hκh]
      linarith
  · obtain ⟨Z', hZ', hle⟩ :=
      exists_commuting_rank_le (unitaryFamily U hU) hh hκ hG' (matrixOperator X)
    obtain ⟨Z, rfl⟩ := matrixOperator_surjective Z'
    refine ⟨Z, hcomm' Z hZ', ?_⟩
    rw [← matrixOperator_sub, finrank_range_matrixOperator] at hle
    have hsum : ∀ x, (finrank ℂ ↥(LinearMap.range
        (commutator (unitaryIsometry (U x) (hU x)) (matrixOperator X))) : ℝ) =
        ((U x * X - X * U x).rank : ℝ) := fun x => by
      rw [commutator_unitaryIsometry, finrank_range_matrixOperator]
    simp only [unitaryFamily_apply] at hle
    have hle2 : κ * h * ((X - Z).rank : ℝ) ≤ 4 * ∑ j, ((U j * X - X * U j).rank : ℝ) := by
      refine hle.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ => hsum j
    rw [div_mul_eq_mul_div, le_div_iff₀ hκh]
    linarith
  · have hss : ∀ Y, IsInvariantUnder (unitaryFamily U hU) Y →
        finrank ℂ (EuclideanSpace ℂ (Fin N)) * finrank ℂ ↥(toEuclideanSubspace W ⊓ Y) ≤
          finrank ℂ (toEuclideanSubspace W) * finrank ℂ Y := by
      intro Y hY
      have hY' := (isInvariantUnder_iff hU (Y.map (euclideanEquiv N).toLinearMap)).1
        (by rw [toEuclideanSubspace_map_euclideanEquiv]; exact hY)
      have := hW _ hY'
      rw [← finrank_toEuclideanSubspace, toEuclideanSubspace_inf,
        toEuclideanSubspace_map_euclideanEquiv, ← finrank_toEuclideanSubspace W,
        ← finrank_toEuclideanSubspace (Y.map (euclideanEquiv N).toLinearMap),
        toEuclideanSubspace_map_euclideanEquiv] at this
      rw [finrank_euclideanSpace, Fintype.card_fin]
      exact this
    have := semistable_mapDefect (unitaryFamily U hU) hh hκ hG' _ hss
    rw [hdef, finrank_toEuclideanSubspace, finrank_euclideanSpace, Fintype.card_fin] at this
    exact this

end B0139
