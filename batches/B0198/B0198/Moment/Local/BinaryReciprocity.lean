module

public import B0198.Moment.Local.CupProduct
public import B0198.Moment.Local.BinarySign
public import B0198.Moment.Local.GaloisTransport
public import B0198.Moment.Local.ArchimedeanEmbedding
public import B0198.Cohomology.Compatible
public import B0198.Cohomology.EmbeddingIndependence
public import B0198.Cohomology.EvenBrauerSupport
public import B0198.RamifiedCharacters.Arithmetic.AdicLocalization
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Cohomology B0198.RamifiedCharacters

theorem binary_cup_reciprocity : BinaryCupReciprocity := by
  intro F L _ _ _ _ _ M _ _ _ _ stab u w uc wc ucr wcr Z odd e cob hout
  let ε := closureEquiv F L
  let T := galoisTransport F L
  have Tc : Continuous T := continuous_galoisTransport F L
  have ec : IsLocallyConstant (Function.uncurry e) := cup_isLocallyConstant stab uc wc
  have ecyc : ∀ g h k, e g h + e (g * h) k = e h k + e g (h * k) := cup_cocycle ucr wcr
  let E : (absoluteUnits F).G → (absoluteUnits F).G → ZMod 2 := fun σ τ => e (T σ) (T τ)
  have Ecc : CentralCocycle E := by
    refine ⟨ec.comp_continuous (Tc.prodMap Tc), fun σ τ ρ => ?_⟩
    have m1 : T (σ * τ) = T σ * T τ := map_mul T σ τ
    have m2 : T (τ * ρ) = T τ * T ρ := map_mul T τ ρ
    change e (T σ) (T τ) + e (T (σ * τ)) (T ρ) = e (T τ) (T ρ) + e (T σ) (T (τ * ρ))
    rw [m1, m2]
    exact ecyc _ _ _
  let c : (absoluteUnits F).Two := rootCochain fun σ τ => binarySign F (E σ τ)
  have hc : IsTwoCocycle c := rootCochain_closed (centralCocycle_comp (binarySign F) Ecc)
  have split_of : ∀ (k : Type) [Field k] (i : F →+* k)
      (f : AlgebraicClosure F →+* AlgebraicClosure k)
      (s : Localization (absoluteUnits F) (absoluteUnits k)),
      ExtendsEmbedding i f → InducedBy s f → ∀ H : Subgroup Gal(L/F),
      (∀ g, T (s.res g) ∈ H) → cob H → SplitsAt i c := by
    intro k _ i f s hf hs H mem hcob
    obtain ⟨b, hb, hbe⟩ := hcob
    refine ⟨f, s, hf, hs, ?_⟩
    have hp : s.pull c = rootCochain fun g h => binarySign k (E (s.res g) (s.res h)) :=
      pull_rootCochain hs E
    rw [hp]
    apply (rootCochain_boundary _).mpr
    apply centralBoundary_comp (binarySign k)
    let θ : (absoluteUnits k).G → H := fun g => ⟨T (s.res g), mem g⟩
    have θc : Continuous θ := (Tc.comp s.continuous).subtype_mk mem
    refine ⟨fun g => b (θ g), hb.comp_continuous θc, fun g h => ?_⟩
    have m : θ g * θ h = θ (g * h) := by
      apply Subtype.ext
      change T (s.res g) * T (s.res h) = T (s.res (g * h))
      rw [map_mul s.res]
      exact (map_mul T _ _).symm
    show b (θ g) + b (θ h) - b (θ (g * h)) = E (s.res g) (s.res h)
    rw [← m]
    exact (hbe (θ g) (θ h)).symm
  have finite_case : ∀ p : PrimeIdeal F,
      (cob (decomposition L (.inl p)) → SplitsAt (algebraMap F (p.adicCompletion F)) c) ∧
      ((2 : 𝓞 F) ∉ p.asIdeal → SplitsAt (algebraMap F (p.adicCompletion F)) c →
        cob (decomposition L (.inl p))) := by
    intro p
    obtain ⟨prime, lies⟩ := primeAbove_spec (L := L) p
    obtain ⟨j, ρ, hj, ρc, act⟩ := adic_embedding F L p (primeAbove L p) prime lies
      (AlgebraicClosure (p.adicCompletion F))
    let f : AlgebraicClosure F →+* AlgebraicClosure (p.adicCompletion F) :=
      j.comp (ε.symm : AlgebraicClosure F →+* L)
    have hf : ExtendsEmbedding (algebraMap F (p.adicCompletion F)) f := fun x => by
      change j (ε.symm (algebraMap F (AlgebraicClosure F) x)) = _
      rw [AlgEquiv.commutes]
      exact hj x
    obtain ⟨s, hs, -⟩ := fieldLocalization F (p.adicCompletion F) _ f hf
    have θ : ∀ g : Gal(AlgebraicClosure (p.adicCompletion F)/p.adicCompletion F),
        T (s.res g) = (ρ g).val := fun g => by
      apply AlgEquiv.ext
      intro z
      apply j.injective
      let σ : Gal(AlgebraicClosure F/F) := s.res g
      have h : f (σ (ε z)) = g (f (ε z)) := hs.1 g (ε z)
      change j (ε.symm (σ (ε z))) = g (j (ε.symm (ε z))) at h
      rw [AlgEquiv.symm_apply_apply] at h
      exact h.trans (act g z)
    refine ⟨fun hcob => split_of _ _ f s hf hs _ (fun g => by
      have hg := (ρ g).property
      rw [← θ g] at hg
      exact hg) hcob,
      fun hodd hsp => ?_⟩
    have : CharZero (p.adicCompletion F) :=
      charZero_of_injective_algebraMap (algebraMap F _).injective
    have hb := embeddingIndependence F _ _ c hc hsp f s hf hs
    have hp : s.pull c =
        rootCochain fun g h => binarySign (p.adicCompletion F) (E (s.res g) (s.res h)) :=
      pull_rootCochain hs E
    rw [hp] at hb
    obtain ⟨β, hβ, hβe⟩ := centralBoundary_of_comp
      (AddEquiv.ofBijective _ (binarySign_bijective (p.adicCompletion F)))
      (c := fun g h => E (s.res g) (s.res h)) ((rootCochain_boundary _).mp hb)
    refine (adic_localization F L p (primeAbove L p) hodd prime lies
      (AlgebraicClosure (p.adicCompletion F)) j hj ρ ρc act (fun x y => e x y)
      (ec.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val))
      (fun x y z => ecyc x y z)).mp ⟨β, hβ, fun g h => ?_⟩
    have hgh := hβe g h
    change β g + β h - β (g * h) = e (T (s.res g)) (T (s.res h)) at hgh
    rw [θ, θ] at hgh
    exact hgh.symm
  have infinite_split : ∀ v : InfinitePlace F, SplitsAt (algebraMap F v.Completion) c := by
    intro v
    obtain ⟨ι, hιe, hιm⟩ := embeddingAbove_spec L v
    obtain ⟨f₀, hf₀, hdec⟩ := archimedean_embedding v ι hιm
    let f : AlgebraicClosure F →+* AlgebraicClosure v.Completion :=
      f₀.comp (ε.symm : AlgebraicClosure F →+* L)
    have hf : ExtendsEmbedding (algebraMap F v.Completion) f := fun x => by
      change f₀ (ε.symm (algebraMap F (AlgebraicClosure F) x)) = _
      rw [AlgEquiv.commutes]
      exact hf₀ x
    obtain ⟨s, hs, -⟩ := fieldLocalization F v.Completion _ f hf
    have hD : decomposition L (.inr v) = infiniteDecomposition L ι := by
      change (embeddingAbove L v).elim ⊤ (infiniteDecomposition L) = _
      rw [hιe]
      rfl
    refine split_of _ _ f s hf hs _ (fun g => ?_) (hout (.inr v) fun _ _ h => by cases h)
    rw [hD]
    refine hdec g (T (s.res g)) fun z => ?_
    let σ : Gal(AlgebraicClosure F/F) := s.res g
    let τ : Gal(AlgebraicClosure v.Completion/v.Completion) := g
    have h : f (σ (ε z)) = τ (f (ε z)) := hs.1 g (ε z)
    change f₀ (ε.symm (σ (ε z))) = τ (f₀ (ε.symm (ε z))) at h
    rw [AlgEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨r, hr⟩ := compatible_exists F
  let S : Set (PrimeIdeal F) := {p | p ∈ Z ∧ ¬ cob (decomposition L (.inl p))}
  have key : ramificationSet r c = Sum.inl '' S := by
    ext v
    rcases v with p | v
    · rw [Sum.inl_injective.mem_set_image]
      change ¬ IsBoundary ((r (.inl p)).pull c) ↔ p ∈ Z ∧ ¬ cob (decomposition L (.inl p))
      by_cases hp : p ∈ Z
      · rw [and_iff_right hp]
        exact not_congr ((hr.finite_iff hc p).trans
          ⟨(finite_case p).2 (odd p hp), (finite_case p).1⟩)
      · have hb : IsBoundary ((r (.inl p)).pull c) := (hr.finite_iff hc p).mpr
          ((finite_case p).1 (hout (.inl p) fun q hq h => hp (by
            rw [Sum.inl_injective h]
            exact hq)))
        exact ⟨fun h => absurd hb h, fun h => absurd h.1 hp⟩
    · have hn : Sum.inr v ∉ Sum.inl '' S := by
        rintro ⟨q, -, h⟩
        cases h
      have hb : IsBoundary ((r (.inr v)).pull c) := (hr.infinite_iff hc v).mpr (infinite_split v)
      exact ⟨fun h => absurd hb h, fun h => absurd h hn⟩
  have fin : (Sum.inl '' S : Set (B0198.Cohomology.Place F)).Finite :=
    ((Z.finite_toSet).subset fun p (hp : p ∈ S) => hp.1).image _
  have sub : Sum.inl '' S ⊆ oddPlaces F := by
    rintro _ ⟨p, hp, rfl⟩
    exact odd p hp.1
  have tors : ∀ v, IsBoundary ((r v).pull c + (r v).pull c) := by
    intro v
    have hcc : c + c = 0 := rootCochain_double _
    rw [← map_add, hcc, map_zero]
    exact ⟨fun _ => 0, IsLocallyConstant.const _, fun g h => by simp⟩
  have ev := evenBrauerSupport F r hr c hc (by rw [key]; exact fin) (by rw [key]; exact sub) tors
  rw [key, Set.ncard_image_of_injective _ Sum.inl_injective] at ev
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  exact ev

end B0198.Moment.Local
