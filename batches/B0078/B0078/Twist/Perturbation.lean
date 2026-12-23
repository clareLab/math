module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import B0078.Twist.Encoding

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace Perturbation

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B]

theorem finite_not_injective (ψ δ : A →ₗ[ℂ] B) (hψ : Function.Injective ψ) :
    {ε : ℂ | ¬ Function.Injective (ψ - ε • δ)}.Finite := by
  obtain ⟨l, hl⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hψ)
  refine ((Module.End.finite_hasEigenvalue (l ∘ₗ δ)).image fun μ => μ⁻¹).subset ?_
  intro ε hε
  simp only [Set.mem_ofPred_eq, injective_iff_map_eq_zero, not_forall] at hε
  obtain ⟨v, hv, hv0⟩ := hε
  have h1 : ψ v = ε • δ v := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hv
    exact hv
  have h2 : v = ε • (l ∘ₗ δ) v := by
    have := congrArg l h1
    rw [← LinearMap.comp_apply l ψ, hl, LinearMap.id_apply, map_smul] at this
    exact this
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h2
    exact hv0 h2
  refine ⟨ε⁻¹, ?_, inv_inv ε⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, hv0⟩
  rw [Module.End.mem_eigenspace_iff]
  calc (l ∘ₗ δ) v = ε⁻¹ • (ε • (l ∘ₗ δ) v) := by rw [smul_smul, inv_mul_cancel₀ hε0, one_smul]
    _ = ε⁻¹ • v := by rw [← h2]

lemma exists_compl_inj (φ : A →ₗ[ℂ] B) :
    ∃ S : Submodule ℂ A, Function.Injective (φ ∘ₗ S.subtype) ∧
      finrank ℂ S = finrank ℂ (LinearMap.range φ) := by
  obtain ⟨S, hS⟩ := (LinearMap.ker φ).exists_isCompl
  refine ⟨S, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have h1 : (s : A) ∈ LinearMap.ker φ := hs
    have h2 := Submodule.disjoint_def.mp hS.disjoint s h1 s.2
    exact Subtype.ext h2
  · have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := Submodule.finrank_add_eq_of_isCompl hS
    omega

theorem finite_rank_drop (φ D : A →ₗ[ℂ] B) :
    {ε : ℂ | finrank ℂ (LinearMap.range (φ - ε • D)) < finrank ℂ (LinearMap.range φ)}.Finite := by
  obtain ⟨S, hinj, hS⟩ := exists_compl_inj φ
  refine (finite_not_injective (φ ∘ₗ S.subtype) (D ∘ₗ S.subtype) hinj).subset ?_
  intro ε hε hinjε
  simp only [Set.mem_ofPred_eq] at hε
  have heq : (φ - ε • D) ∘ₗ S.subtype = φ ∘ₗ S.subtype - ε • (D ∘ₗ S.subtype) := by
    ext x; simp
  have h1 : finrank ℂ (LinearMap.range ((φ - ε • D) ∘ₗ S.subtype)) = finrank ℂ S := by
    rw [heq]; exact LinearMap.finrank_range_of_inj hinjε
  have h2 := Submodule.finrank_mono (LinearMap.range_comp_le_range S.subtype (φ - ε • D))
  omega

theorem finite_rank_not_up (φ D : A →ₗ[ℂ] B) {u : A} (hu : φ u = 0)
    (hD : D u ∉ LinearMap.range φ) :
    {ε : ℂ | finrank ℂ (LinearMap.range (φ - ε • D)) ≤ finrank ℂ (LinearMap.range φ)}.Finite := by
  obtain ⟨S, hinj, hS⟩ := exists_compl_inj φ
  let ψ : S × ℂ →ₗ[ℂ] B :=
    LinearMap.coprod (φ ∘ₗ S.subtype) (-(LinearMap.toSpanSingleton ℂ B (D u)))
  let δ : S × ℂ →ₗ[ℂ] B := LinearMap.coprod (D ∘ₗ S.subtype) 0
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, c⟩ h
    have h' : φ s = c • D u := by
      have : φ s + -(c • D u) = 0 := by simpa [ψ] using h
      rwa [← sub_eq_add_neg, sub_eq_zero] at this
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul] at h'
      have : s = 0 := hinj (by simpa using h')
      rw [this, Prod.mk_zero_zero]
    · exact absurd ⟨c⁻¹ • (s : A), by rw [map_smul, h', smul_smul, inv_mul_cancel₀ hc,
        one_smul]⟩ hD
  refine ((finite_not_injective ψ δ hψ).union (Set.finite_singleton 0)).subset ?_
  intro ε hε
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at hne
  obtain ⟨hinjε, hε0⟩ := hne
  simp only [Set.mem_ofPred_eq] at hε
  have hle : LinearMap.range (ψ - ε • δ) ≤ LinearMap.range (φ - ε • D) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(x.1 : A) + (x.2 / ε) • u, ?_⟩
    simp only [ψ, δ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coprod_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.neg_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.zero_apply, add_zero, map_add, map_smul, hu,
      zero_sub]
    rw [smul_neg, smul_smul, div_mul_cancel₀ _ hε0]
    abel
  have h1 := LinearMap.finrank_range_of_inj hinjε
  have h2 := Submodule.finrank_mono hle
  rw [h1, finrank_prod, Module.finrank_self] at h2
  omega

theorem mem_range_of_max {κ : Type} [Fintype κ] {A B : κ → Type}
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    (φ D : ∀ k, A k →ₗ[ℂ] B k)
    (h : ∀ ε : ℂ, ∑ k, finrank ℂ (LinearMap.range (φ k - ε • D k)) ≤
      ∑ k, finrank ℂ (LinearMap.range (φ k)))
    (k : κ) {u : A k} (hu : φ k u = 0) : D k u ∈ LinearMap.range (φ k) := by
  by_contra hD
  have hfin := (Set.finite_iUnion fun k' => finite_rank_drop (φ k') (D k')).union
    (finite_rank_not_up (φ k) (D k) hu hD)
  obtain ⟨ε, hε⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists, not_lt, not_le] at hε
  have := Finset.sum_lt_sum (s := Finset.univ) (fun k' _ => hε.1 k') ⟨k, Finset.mem_univ _, hε.2⟩
  exact absurd (h ε) (not_le.mpr this)

end Perturbation

end

end B0078
