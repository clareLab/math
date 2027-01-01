module

public import B0198.Moment.Local.Conditions
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

public section

namespace B0198.Moment.Local

open NumberField B0198.Twists ComplexConjugate InfinitePlace.Completion

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem real_mem_range_extensionEmbedding (v : InfinitePlace F) (x : ℝ) :
    ∃ y : v.Completion, extensionEmbedding v y = x := by
  rcases v.isReal_or_isComplex with hv | hv
  · obtain ⟨y, hy⟩ := surjective_extensionEmbeddingOfIsReal hv x
    exact ⟨y, by rw [← extensionEmbeddingOfIsReal_apply hv, hy]⟩
  · exact surjective_extensionEmbedding_of_isComplex hv x

omit [NumberField F] in
theorem extensionEmbedding_algebraMap (v : InfinitePlace F) (a : F) :
    extensionEmbedding v (algebraMap F v.Completion a) = v.embedding a := by
  rw [AbsoluteValue.Completion.algebraMap_def, extensionEmbedding_coe]
  simp [WithAbs.algebraMap_right_apply]

omit [NumberField F] in
theorem lift_surjective (v : InfinitePlace F) :
    let _ : Algebra v.Completion ℂ := (extensionEmbedding v).toAlgebra
    Function.Surjective
      (IsAlgClosed.lift : AlgebraicClosure v.Completion →ₐ[v.Completion] ℂ) := by
  intro _
  let κ : AlgebraicClosure v.Completion →ₐ[v.Completion] ℂ := IsAlgClosed.lift
  have hR : ∀ r : ℝ, ∃ s, κ s = r := fun r => by
    obtain ⟨y, hy⟩ := real_mem_range_extensionEmbedding v r
    exact ⟨algebraMap v.Completion _ y, by rw [κ.commutes]; exact hy⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure v.Completion) two_pos
  have e : κ t ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have hI : ∃ s, κ s = Complex.I := by
    have m : (κ t - Complex.I) * (κ t + Complex.I) = 0 := by
      linear_combination e - Complex.I_sq
    rcases mul_eq_zero.mp m with h | h
    · exact ⟨t, sub_eq_zero.mp h⟩
    · exact ⟨-t, by rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]⟩
  intro z
  obtain ⟨a, ha⟩ := hR z.re
  obtain ⟨b, hb⟩ := hR z.im
  obtain ⟨c, hc⟩ := hI
  refine ⟨a + c * b, ?_⟩
  change κ (a + c * b) = z
  rw [map_add, map_mul, ha, hb, hc, mul_comm]
  exact Complex.re_add_im z

theorem norm_eq_of_fixes_real (t : ℂ ≃+* ℂ) (ht : ∀ x : ℝ, t x = x) (z : ℂ) :
    ‖t z‖ = ‖z‖ := by
  let a : ℂ →ₐ[ℝ] ℂ :=
    { t.toRingHom with
      commutes' := fun x => by
        simp only [Complex.coe_algebraMap]
        exact ht x }
  rcases Complex.real_algHom_eq_id_or_conj a with h | h
  · have e : t z = z := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h
    rw [e]
  · have e : t z = conj z := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h
    rw [e, Complex.norm_conj]

omit [NumberField F] in
theorem embeddingAbove_spec (L : Type) [Field L] [Algebra F L] [IsAlgClosure F L]
    (v : InfinitePlace F) :
    ∃ ι : L →+* ℂ, embeddingAbove L v = some ι ∧
      InfinitePlace.mk (ι.comp (algebraMap F L)) = v := by
  let : Algebra F ℂ := v.embedding.toAlgebra
  have : Algebra.IsAlgebraic F L := IsAlgClosure.isAlgebraic
  let j : L →ₐ[F] ℂ := IsAlgClosed.lift
  have hj : InfinitePlace.mk ((j : L →+* ℂ).comp (algebraMap F L)) = v := by
    rw [j.comp_algebraMap]
    exact InfinitePlace.mk_embedding v
  obtain ⟨ι, h1, h2⟩ := Classical.epsilon_spec (p := fun ι : Option (L →+* ℂ) =>
    ∃ j, ι = some j ∧ InfinitePlace.mk (j.comp (algebraMap F L)) = v) ⟨some j, j, rfl, hj⟩
  exact ⟨ι, h1, h2⟩

omit [NumberField F] in
theorem archimedean_embedding {L : Type} [Field L] [Algebra F L] (v : InfinitePlace F)
    (ι : L →+* ℂ) (hι : InfinitePlace.mk (ι.comp (algebraMap F L)) = v) :
    ∃ f : L →+* AlgebraicClosure v.Completion,
      (∀ a : F, f (algebraMap F L a) =
        algebraMap v.Completion (AlgebraicClosure v.Completion) (algebraMap F v.Completion a)) ∧
      ∀ (g : Gal(AlgebraicClosure v.Completion/v.Completion)) (σ : Gal(L/F)),
        (∀ z, f (σ z) = g (f z)) → σ ∈ infiniteDecomposition L ι := by
  let : Algebra v.Completion ℂ := (extensionEmbedding v).toAlgebra
  let κ : AlgebraicClosure v.Completion ≃ₐ[v.Completion] ℂ :=
    AlgEquiv.ofBijective (IsAlgClosed.lift : AlgebraicClosure v.Completion →ₐ[v.Completion] ℂ)
      ⟨(IsAlgClosed.lift :
        AlgebraicClosure v.Completion →ₐ[v.Completion] ℂ).toRingHom.injective, lift_surjective v⟩
  obtain ⟨ι', hι', nι'⟩ : ∃ ι' : L →+* ℂ, ι'.comp (algebraMap F L) = v.embedding ∧
      ∀ z, ‖ι' z‖ = ‖ι z‖ := by
    rcases InfinitePlace.mk_eq_iff.mp (hι.trans (InfinitePlace.mk_embedding v).symm) with h | h
    · exact ⟨ι, h, fun _ => rfl⟩
    · refine ⟨ComplexEmbedding.conjugate ι, ?_, fun z => ?_⟩
      · rw [← h]
        exact RingHom.ext fun a => by
          simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq]
      · rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  refine ⟨(κ.symm : ℂ →+* AlgebraicClosure v.Completion).comp ι', fun a => ?_, fun g σ hg => ?_⟩
  · change κ.symm (ι' (algebraMap F L a)) = _
    rw [← RingHom.comp_apply ι', hι', ← extensionEmbedding_algebraMap, ← κ.symm.commutes]
    rfl
  · change ∀ x, ‖ι (σ x)‖ = ‖ι x‖
    intro x
    rw [← nι', ← nι']
    let t : ℂ ≃+* ℂ := (κ.symm.toRingEquiv.trans g.toRingEquiv).trans κ.toRingEquiv
    have e : ι' (σ x) = t (ι' x) := by
      change _ = κ (g (κ.symm (ι' x)))
      rw [← show κ.symm (ι' (σ x)) = g (κ.symm (ι' x)) from hg x, AlgEquiv.apply_symm_apply]
    rw [e]
    apply norm_eq_of_fixes_real t
    intro r
    obtain ⟨y, hy⟩ := real_mem_range_extensionEmbedding v r
    rw [← hy]
    change κ (g (κ.symm (algebraMap v.Completion ℂ y))) = algebraMap v.Completion ℂ y
    rw [κ.symm.commutes, g.commutes, κ.commutes]

end B0198.Moment.Local
