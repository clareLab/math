module

public import B0175.Embedding.Automorphism
public import B0175.Entropy.SequenceEntropy
public import B0175.Entropy.AlphabetChange
public import B0175.Entropy.KazhdanEveryValue

@[expose] public section

namespace B0175

open B0080

open MeasureTheory Lueck

variable (S : Lueck.Setting)

open Classical in
noncomputable def extendedGenerators : Finset (ExtendedGroup S) :=
  Finset.univ.image (fun t : S.F => baseInclusion S (S.u₁ t)) ∪
    Finset.univ.image (fun t : S.F => baseInclusion S (S.u₂ t)) ∪
      {Monoid.Coprod.inr (FreeGroup.of 0), Monoid.Coprod.inr (FreeGroup.of 1)}

theorem baseInclusion_mem_closure (g : S.G) :
    baseInclusion S g ∈ Subgroup.closure (extendedGenerators S : Set (ExtendedGroup S)) := by
  classical
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
    apply Subgroup.subset_closure
    rw [Finset.mem_coe]
    simp only [extendedGenerators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨Multiplicative.toAdd m, rfl⟩)
  | inr n =>
    apply Subgroup.subset_closure
    rw [Finset.mem_coe]
    simp only [extendedGenerators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨Multiplicative.toAdd n, rfl⟩)
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

theorem inr_mem_closure (e : FreeGroup (Fin 2)) :
    (Monoid.Coprod.inr e : ExtendedGroup S) ∈
      Subgroup.closure (extendedGenerators S : Set (ExtendedGroup S)) := by
  classical
  have h : Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) ≤
      (Subgroup.closure (extendedGenerators S : Set (ExtendedGroup S))).comap
        Monoid.Coprod.inr := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    rw [Finset.mem_coe]
    fin_cases i <;> simp [extendedGenerators]
  rw [FreeGroup.closure_range_of] at h
  exact h (Subgroup.mem_top e)

theorem closure_extendedGenerators :
    Subgroup.closure (extendedGenerators S : Set (ExtendedGroup S)) = ⊤ := by
  refine eq_top_iff.2 fun d _ => ?_
  clear ‹d ∈ ⊤›
  induction d using Monoid.Coprod.induction_on with
  | inl b => exact baseInclusion_mem_closure S ((toBaseGroup S).symm b)
  | inr e => exact inr_mem_closure S e
  | mul x y hx hy => exact mul_mem hx hy

theorem twistHom_extendedGenerators (r : FreeGroup (Fin 2)) :
    ∀ s ∈ extendedGenerators S, ∃ k, twistHom S r s = k * s * k⁻¹ := by
  classical
  intro s hs
  simp only [extendedGenerators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | rfl | rfl)
  · refine ⟨1, ?_⟩
    have h := DFunLike.congr_fun (twistHom_comp_baseInclusion S r) (S.u₁ t)
    rw [MonoidHom.comp_apply] at h
    rw [h, one_mul, inv_one, mul_one]
    simp [positionEmbedding, Lueck.Setting.u₁]
  · refine ⟨Monoid.Coprod.inr r, ?_⟩
    have h := DFunLike.congr_fun (twistHom_comp_baseInclusion S r) (S.u₂ t)
    rw [MonoidHom.comp_apply] at h
    rw [h]
    simp [positionEmbedding, Lueck.Setting.u₂, conjugation_apply]
  · exact ⟨1, by simp [twistHom]⟩
  · exact ⟨1, by simp [twistHom]⟩

theorem twist_symm_apply (d : ExtendedGroup S) :
    (twist S).symm d = twistHom S (FreeGroup.of 1)⁻¹ d := rfl

theorem twist_extendedGenerators :
    ∀ s ∈ extendedGenerators S, ∃ k, twist S s = k * s * k⁻¹ :=
  twistHom_extendedGenerators S _

theorem twist_symm_extendedGenerators :
    ∀ s ∈ extendedGenerators S, ∃ k, (twist S).symm s = k * s * k⁻¹ :=
  twistHom_extendedGenerators S _

noncomputable abbrev kazhdanGroup : Type :=
  augmentationKernel S.p (wreathSubgroup (extendedGenerators S))

noncomputable def kazhdanMap : ExtendedGroup S →* kazhdanGroup S :=
  diagonalUnitEmbedding S.p (wreathSubgroup (extendedGenerators S))
    (diagonalEmbedding (closure_extendedGenerators S))
    (diagonalEmbedding_mem_commutator (closure_extendedGenerators S))

theorem kazhdanMap_injective : Function.Injective (kazhdanMap S) :=
  diagonalUnitEmbedding_injective S.p _ _ _ (diagonalEmbedding_injective _)

noncomputable def kazhdanTwist : MulAut (kazhdanGroup S) :=
  kernelAutomorphism S.p (wreathSubgroup (extendedGenerators S))
    (embeddingAutomorphism (closure_extendedGenerators S) (twist_extendedGenerators S)
      (twist_symm_extendedGenerators S))

theorem kazhdanTwist_kazhdanMap (d : ExtendedGroup S) :
    kazhdanTwist S (kazhdanMap S d) = kazhdanMap S (twist S d) :=
  kernelAutomorphism_diagonalUnitEmbedding S.p _ _ _ _ (twist S)
    (fun f => embeddingAutomorphism_embedding _ _ _ f) d

theorem kazhdanMap_chain (R : ℕ → Subgroup (ExtendedGroup S)) (hR : IsResidualChain R)
    (hRp : ∀ j, HasPowerIndex S.p (R j)) :
    ∃ c : ℕ → Subgroup (kazhdanGroup S), IsResidualChain c ∧ (∀ j, HasPowerIndex S.p (c j)) ∧
      (∀ j, (c j).comap (kazhdanMap S) = R j) ∧
        ⨅ j, ((kazhdanMap S).range ⊔ c j) = (kazhdanMap S).range := by
  have hS := closure_extendedGenerators S
  obtain ⟨L, hL, hidxL, hcomap, hrange⟩ := exists_residualChain hS S.prime.out hR hRp
  refine ⟨kernelChain S.p _ L hL.1, ⟨kernelChain_normal S.p _ L hL.1, fun j => ⟨?_⟩,
    kernelChain_antitone S.p _ hL, iInf_kernelChain S.p _ (diagonalEmbedding hS)
      (diagonalEmbedding_mem_commutator hS) (diagonalEmbedding_injective hS) hL hrange⟩,
    index_kernelChain S.p _ hL hidxL, fun j => ?_, ?_⟩
  · obtain ⟨e, he⟩ := index_kernelChain S.p _ hL hidxL j
    rw [he]
    exact pow_ne_zero _ S.prime.out.ne_zero
  · rw [kazhdanMap, comap_kernelChain, hcomap]
  · refine le_antisymm (fun g hg => ?_) (le_iInf fun j => le_sup_left)
    exact mem_range_of_forall_mem_sup S.p _ _ _ hL hrange g (Subgroup.mem_iInf.mp hg)

theorem entropy_sequence_along_automorphism (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesEntropySequences p G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Countable (kazhdanGroup (Lueck.Setting.ofPrime p)) := countable_of_fg
  refine ⟨kazhdanGroup (Lueck.Setting.ofPrime p), inferInstance, inferInstance,
    hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel _ _),
    kazhdanTwist (Lueck.Setting.ofPrime p), fun L _ => ?_⟩
  obtain ⟨s, X, μ, hXc, hXs, hμ, hμX, hμs, hval⟩ := entropy_sequence_of_embedding
    (Lueck.Setting.ofPrime p) (kazhdanMap_injective _) (kazhdanTwist _)
    (kazhdanTwist_kazhdanMap _) (kazhdanMap_chain _) L
  have e := Finite.equivFin (SequenceAlphabet (Lueck.Setting.ofPrime p) s)
  refine ⟨Nat.card (SequenceAlphabet (Lueck.Setting.ofPrime p) s),
    relabel e '' X, μ.map (relabel e),
    isClosed_relabel_image e hXc, fun g x hx => shift_mem_relabel_image e hXs g hx,
    (Measure.isProbabilityMeasure_map_iff (measurable_relabel e).aemeasurable).mpr hμ,
    map_relabel_image e μ hμX, map_relabel_shift e μ hμs, fun a ha => ?_⟩
  obtain ⟨c, hc, hcp, hcb⟩ := hval a ha
  refine ⟨c, hc, hcp, fun b => ?_⟩
  rw [soficMeasureEntropy_relabel, soficTopologicalEntropy_relabel]
  exact hcb b

end B0175
