module

public import B0193.Arithmetic.FrobeniusRestriction
import all B0193.Arithmetic.OrdinaryClassGroup
import
  Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldMathlibArtin

public section

open ClassFieldTheory NumberField IsDedekindDomain
open ClassFieldTheory.SmallHilbertClassFieldComparison
open scoped nonZeroDivisors

namespace B0193

private theorem artin_frobenius {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (F : Type) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    (hu : Algebra.FormallyUnramified (𝓞 K) (𝓞 F))
    [Algebra F Ω] [IsScalarTower K F Ω] (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal]
    (g : Ω ≃ₐ[K] Ω) (hg : IsAbsoluteFrobenius P g) (f : F ≃ₐ[K] F)
    (hf : ∀ x : F, algebraMap F Ω (f x) = g (algebraMap F Ω x))
    (v : (Ideal (𝓞 K))⁰) (hv : v.val = P.comap (integerEmbedding K Ω)) :
    ∃ V : HeightOneSpectrum (𝓞 K), V.asIdeal = v.val ∧
      f = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := F) V := by
  let G := F ≃ₐ[K] F
  let Q := P.comap (integerEmbedding F Ω)
  have hQ : Q.IsMaximal := maximal_contraction F Ω P
  have hv' : v.val.IsMaximal := hv.symm ▸ maximal_contraction K Ω P
  let V : HeightOneSpectrum (𝓞 K) := ⟨v.val, inferInstance,
    mem_nonZeroDivisors_iff_ne_zero.mp v.property⟩
  let W : HeightOneSpectrum (𝓞 F) := ⟨Q, inferInstance, Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩
  have ho : W.asIdeal.LiesOver V.asIdeal := ⟨hv.trans (contraction_under K F Ω P).symm⟩
  have hl := Algebra.formallyUnramified_iff_forall.mp hu ⟨Q, inferInstance⟩
  have he := GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt V W ho hl
  have ha : IsArithFrobAt (𝓞 K) f Q := by
    intro x
    change integerEmbedding F Ω (f • x - x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) ∈ P
    rw [map_sub, map_pow, show Q.under (𝓞 K) = _ from contraction_under K F Ω P,
      show integerEmbedding F Ω (f • x) = g • integerEmbedding F Ω x from Subtype.ext (hf x.val)]
    exact hg _
  have hb : IsArithFrobAt (𝓞 K) (arithmeticFrobeniusAt (K := K) W) Q :=
    IsArithFrobAt.arithFrobAt (𝓞 K) G W.asIdeal
  have hi := IsArithFrobAt.mul_inv_mem_inertia ha hb
  have hf' := (finite_unramified K F).mpr hu (f * (arithmeticFrobeniusAt (K := K) W)⁻¹)
    ⟨Q, hQ, Ideal.mem_inertia.mp hi⟩
  exact ⟨V, rfl, (mul_inv_eq_one.mp hf').trans he.symm⟩

private theorem hilbert_frobenius {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (F : FiniteAbelianExtension K) (hF : IsSmallHilbertClassField F)
    [Algebra F Ω] [IsScalarTower K F Ω] (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal]
    (g : Ω ≃ₐ[K] Ω) (hg : IsAbsoluteFrobenius P g) (f : F ≃ₐ[K] F)
    (hf : ∀ x : F, algebraMap F Ω (f x) = g (algebraMap F Ω x))
    (v : (Ideal (𝓞 K))⁰) (hv : v.val = P.comap (integerEmbedding K Ω)) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall F hF f =
      ClassGroup.mk0 v := by
  obtain ⟨V, hv', he⟩ := artin_frobenius F hF.1.1 P g hg f hf v hv
  rw [he, arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_prime]
  have hv'' : finitePrimeFractionalIdeal V = FractionalIdeal.mk0 K v := by
    apply Units.ext
    change (↑V.asIdeal : FractionalIdeal (𝓞 K)⁰ K) = ↑v.val
    rw [hv']
  rw [hv'', ClassGroup.mk_mk0]

theorem primary_frobenius : Statements.PrimaryFrobenius := by
  intro p hp K Ω _ _ _ _ _
  obtain ⟨F, hF⟩ := GlobalClassFieldComparison.exists_smallHilbertClassField K
  obtain ⟨E, hE, hG, ⟨a⟩⟩ := hilbert_field K Ω F
  let : NumberField E := NumberField.of_module_finite K E
  have hu := (isEverywhereUnramified_iff_of_algEquiv K F E a).mp hF.1
  let D := E ≃ₐ[K] E
  let : CommGroup D :=
    { (inferInstance : Group D) with mul_comm := isMulCommutative_iff.mp inferInstance }
  have hm := (ordinary_embeddings p K Ω E hu.1 hu.2).mp
  let r : (Ω ≃ₐ[K] Ω) →* D := AlgEquiv.restrictNormalHom E
  have he : ∃ e : ((Ω ≃ₐ[K] Ω) ⧸ abelianProPKernel p (ordinaryRelations K Ω)) ≃*
      CommGroup.primaryComponent D p, ∀ g, r g ∈ CommGroup.primaryComponent D p →
        (e (QuotientGroup.mk g)).val = r g := by
    refine (hm ?_).exists
    intro L _ _ hL _ hf hi
    let : NumberField L := NumberField.of_module_finite K L
    let : IsAbelianGalois K L := { }
    obtain ⟨M, hM, hA, ⟨b⟩⟩ := hilbert_field K (SeparableClosure K) L
    let F' : FiniteAbelianExtension K := ⟨M, hM, hA⟩
    have hu' := (isEverywhereUnramified_iff_of_algEquiv K L F' b).mp ⟨hf, hi⟩
    obtain ⟨g⟩ := hF.2 F' hu'
    exact ⟨a.toAlgHom.comp (g.comp b.toAlgHom)⟩
  obtain ⟨e, he⟩ := he
  let u := arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall F hF
  let w := a.symm.autCongr.trans u
  refine ⟨e.trans (primary_equiv p (G := D) w), ?_⟩
  intro P _ g hg v hv c hc
  let j := E.val.comp a.toAlgHom
  let : Algebra F Ω := j.toRingHom.toAlgebra
  let : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have hw : w (r g) = ClassGroup.mk0 v := by
    refine hilbert_frobenius F hF P g hg (a.symm.autCongr (r g)) ?_ v hv
    intro x
    change algebraMap E Ω (a (a.symm (r g (a x)))) = g (algebraMap E Ω (a x))
    rw [a.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes g E (a x)
  have hw' : w (r (g ^ c)) = ClassGroup.mk0 v ^ c := by rw [map_pow, map_pow, hw]
  have hr : r (g ^ c) ∈ CommGroup.primaryComponent D p := by
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp hc
    exact CommGroup.mem_primaryComponent.mpr ⟨n, w.injective (by rw [map_pow, hw', hn, map_one])⟩
  exact (congrArg w (he _ hr)).trans hw'

end B0193
