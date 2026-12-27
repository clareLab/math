module

public import B0163.Jordan.Main
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0163

open Cardinal Matrix

theorem exists_injective_ringHom_complex (K : Type*) [Field K] [CharZero K] [Countable K] :
    ∃ φ : K →+* ℂ, Function.Injective φ := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have ht' : ¬ (t : Set ℂ).Countable := by
    intro htc
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' ((↑) : t → ℂ) ht
    have h2 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 htc.to_subtype
    rw [Cardinal.mk_complex] at h1
    have h3 : max (max #ℚ #t) ℵ₀ ≤ ℵ₀ := max_le (max_le Cardinal.mkRat.le h2) le_rfl
    exact absurd (h1.trans h3) (not_le.2 Cardinal.aleph0_lt_continuum)
  have : Infinite t := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact ht' (Set.toFinite t).countable
  obtain ⟨j, hj⟩ := exists_injective_nat s
  let e := Infinite.natEmbedding t
  let y : s → ℂ := fun i => (e (j i) : ℂ)
  have hy : AlgebraicIndependent ℚ y :=
    ht.1.comp (fun i => e (j i)) (e.injective.comp hj)
  let R := Algebra.adjoin ℚ (Set.range ((↑) : s → K))
  let ψ : R →ₐ[ℚ] ℂ := (MvPolynomial.aeval y).comp hs.1.aevalEquiv.symm.toAlgHom
  have hψ : Function.Injective ψ :=
    (algebraicIndependent_iff_injective_aeval.1 hy).comp hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := ψ.toRingHom.toAlgebra
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hψ
  have : Algebra.IsAlgebraic R K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := K) (M := ℂ)).toRingHom, RingHom.injective _⟩

variable {K : Type*} [Field K] {Γ : Type*} [Group Γ] {D : ℕ}

theorem exists_subgroup_commute_of_finite_range [CharZero K] (π : Γ →* GL (Fin D) K)
    (hπ : Finite π.range) :
    ∃ B : Subgroup Γ, B.index ≠ 0 ∧ B.index ≤ 9 ^ (2 * D ^ 2) ∧
      ∀ x ∈ B, ∀ y ∈ B, π x * π y = π y * π x := by
  classical
  let S : Set K := ⋃ g ∈ (π.range : Set (GL (Fin D) K)),
    Set.range fun p : Fin D × Fin D => (g : Matrix (Fin D) (Fin D) K) p.1 p.2
  have hS : S.Countable := by
    refine Set.Countable.biUnion (Set.toFinite _).countable fun g _ => Set.countable_range _
  let K₁ := Subfield.closure S
  have hK₁ : Countable K₁ := by
    have h1 := Subfield.cardinalMk_closure_le_max S
    have h2 : #S ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 hS.to_subtype
    exact Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  obtain ⟨φ, hφ⟩ := exists_injective_ringHom_complex K₁
  have hmem : ∀ γ : Γ, ∀ i j : Fin D, (π γ : Matrix (Fin D) (Fin D) K) i j ∈ K₁ :=
    fun γ i j => Subfield.subset_closure
      (Set.mem_biUnion (x := π γ) ⟨γ, rfl⟩ ⟨(i, j), rfl⟩)
  let N : Γ → Matrix (Fin D) (Fin D) K₁ := fun γ => Matrix.of fun i j => ⟨_, hmem γ i j⟩
  have hN : ∀ γ, (N γ).map K₁.subtype = (π γ : Matrix (Fin D) (Fin D) K) := fun γ => by
    ext i j
    rfl
  have hinj : Function.Injective (fun M : Matrix (Fin D) (Fin D) K₁ => M.map K₁.subtype) :=
    fun M M' h => by
      ext i j
      exact congrFun (congrFun h i) j
  have hNmul : ∀ γ δ, N (γ * δ) = N γ * N δ := fun γ δ => hinj (by
    show (N (γ * δ)).map K₁.subtype = (N γ * N δ).map K₁.subtype
    rw [Matrix.map_mul, hN, hN, hN, map_mul, Units.val_mul])
  have hN1 : N 1 = 1 := hinj (by
    show (N 1).map K₁.subtype = (1 : Matrix (Fin D) (Fin D) K₁).map K₁.subtype
    rw [hN, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)])
  have hNinv : ∀ γ, N γ * N γ⁻¹ = 1 := fun γ => by rw [← hNmul, mul_inv_cancel, hN1]
  have hNinv' : ∀ γ, N γ⁻¹ * N γ = 1 := fun γ => by rw [← hNmul, inv_mul_cancel, hN1]
  let ψ : Γ →* GL (Fin D) ℂ :=
    { toFun := fun γ => ⟨(N γ).map φ, (N γ⁻¹).map φ,
        by rw [← Matrix.map_mul, hNinv, Matrix.map_one _ (map_zero _) (map_one _)],
        by rw [← Matrix.map_mul, hNinv', Matrix.map_one _ (map_zero _) (map_one _)]⟩
      map_one' := Units.ext (by
        show (N 1).map φ = 1
        rw [hN1, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun γ δ => Units.ext (by
        show (N (γ * δ)).map φ = (N γ).map φ * (N δ).map φ
        rw [hNmul, Matrix.map_mul]) }
  have hψπ : ∀ γ δ, ψ γ = ψ δ ↔ π γ = π δ := by
    intro γ δ
    constructor
    · intro h
      have h1 : (N γ).map φ = (N δ).map φ := congrArg Units.val h
      have h2 : N γ = N δ := by
        ext i j
        exact congrArg Subtype.val (hφ (congrFun (congrFun h1 i) j))
      apply Units.ext
      rw [← hN, ← hN, h2]
    · intro h
      have h2 : N γ = N δ := hinj (by
        show (N γ).map K₁.subtype = (N δ).map K₁.subtype
        rw [hN, hN, h])
      apply Units.ext
      show (N γ).map φ = (N δ).map φ
      rw [h2]
  have hfin : Finite ψ.range := by
    have : Finite π.range := hπ
    let c : π.range → Γ := fun y => Classical.choose y.2
    have hc : ∀ y : π.range, π (c y) = y := fun y => Classical.choose_spec y.2
    refine Finite.of_surjective (fun y : π.range => (⟨ψ (c y), c y, rfl⟩ : ψ.range)) ?_
    rintro ⟨_, γ, rfl⟩
    refine ⟨⟨π γ, γ, rfl⟩, Subtype.ext ?_⟩
    exact (hψπ _ _).2 (hc _)
  obtain ⟨A, -, hAcomm, hAidx⟩ := jordan_finite_linear_groups D ψ.range hfin
  refine ⟨A.comap ψ.rangeRestrict, ?_, ?_, ?_⟩
  · rw [Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective]
    exact Subgroup.index_ne_zero_of_finite
  · rw [Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective]
    exact hAidx
  · intro x hx y hy
    have h := hAcomm _ hx _ hy
    have h' : ψ (x * y) = ψ (y * x) := by
      rw [map_mul, map_mul]
      exact congrArg Subtype.val h
    rw [← map_mul, ← map_mul]
    exact (hψπ _ _).1 h'

end B0163
