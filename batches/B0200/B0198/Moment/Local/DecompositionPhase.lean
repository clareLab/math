module

public import B0198.Moment.Local.RelativeMap
public import B0198.Moment.Defs
public import B0198.Moment.Local.GaloisTransport
public import B0198.Moment.Local.ArchimedeanEmbedding
public import B0198.Cohomology.FieldLocalization
public import B0198.Cohomology.NumberFieldPhase
public import B0198.RamifiedCharacters.Arithmetic.AdicMultiplicativeOrder
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

@[expose] public section

namespace B0198.Moment.Local

open B0198.Twists NumberField B0198.Cohomology B0198.RamifiedCharacters
open scoped Pointwise

variable (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

noncomputable abbrev decompositionModule (v : B0198.Arithmetic.Place F) : DiscreteModule :=
  (unitsModule F L).restrict (decomposition L v)

structure DecompositionComparison (v : B0198.Arithmetic.Place F) where
  loc : Localization (absoluteUnits F) (localUnits F v)
  group : (localUnits F v).G →* (decompositionModule F L v).G
  continuous : Continuous group
  coeff : (decompositionModule F L v).A →+ (localUnits F v).A
  equivariant : ∀ g a, coeff (group g • a) = g • coeff a
  res_comm : ∀ g, (group g).val = galoisTransport F L (loc.res g)
  incl_comm : ∀ a, coeff a = loc.incl (closureUnits F L a)

variable {F L}

def DecompositionComparison.Injective {v : B0198.Arithmetic.Place F}
    (P : DecompositionComparison F L v) : Prop :=
  ∀ x : (decompositionModule F L v).Two, (decompositionModule F L v).Continuous₂ x →
    (decompositionModule F L v).d₂ x = 0 → IsBoundary (x + x) →
    IsBoundary (fun g h => P.coeff (x (P.group g) (P.group h))) → IsBoundary x

variable (F L)

theorem finite_comparison (p : B0198.Arithmetic.PrimeIdeal F) :
    ∃ P : DecompositionComparison F L (.inl p),
      (∃ f, ExtendsEmbedding (k := p.adicCompletion F) (algebraMap F (p.adicCompletion F)) f ∧
        InducedBy (k := p.adicCompletion F) P.loc f) ∧
      ((2 : 𝓞 F) ∉ p.asIdeal → P.Injective) := by
  let ε := closureEquiv F L
  let T := galoisTransport F L
  obtain ⟨prime, lies⟩ := primeAbove_spec (L := L) p
  let K := p.adicCompletion F
  let M := AlgebraicClosure K
  obtain ⟨j, ρ, hj, ρc, act⟩ := adic_embedding F L p (primeAbove L p) prime lies M
  let f : AlgebraicClosure F →+* M := j.comp (ε.symm : AlgebraicClosure F →+* L)
  have hf : ExtendsEmbedding (algebraMap F K) f := fun x => by
    change j (ε.symm (algebraMap F (AlgebraicClosure F) x)) = _
    rw [AlgEquiv.commutes]
    exact hj x
  obtain ⟨s, hs, -⟩ := fieldLocalization F K _ f hf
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
  let coeff : Additive Lˣ →+ Additive Mˣ := (Units.map j.toMonoidHom).toAdditive
  let P : DecompositionComparison F L (.inl p) :=
    { loc := s
      group := ρ
      continuous := ρc
      coeff := coeff
      equivariant := fun g a => by
        exact Additive.toMul.injective (Units.ext (act g _).symm)
      res_comm := fun g => (θ g).symm
      incl_comm := fun a => by
        apply unitValue_injective (K := K)
        refine Eq.trans ?_ (hs.2 _).symm
        change j (Additive.toMul (a : Additive Lˣ)).val =
          j (ε.symm (ε (Additive.toMul (a : Additive Lˣ)).val))
        rw [AlgEquiv.symm_apply_apply] }
  refine ⟨P, ⟨f, hf, hs⟩, fun hodd x cx dx bx px => ?_⟩
  let D := MulAction.stabilizer Gal(L/F) (primeAbove L p)
  let w : D → D → Lˣ := fun g h => Additive.toMul (x g h : Additive Lˣ)
  have cw : IsLocallyConstant (Function.uncurry w) :=
    cx.comp fun a => Additive.toMul (a : Additive Lˣ)
  have hw : ∀ g h k : D, w g h * w (g * h) k = (g.val • w h k) * w g (h * k) := by
    intro g h k
    have h0 := congrFun (congrFun (congrFun dx g) h) k
    let g' : (decompositionModule F L (.inl p)).G := g
    change g' • x h k - x (g * h) k + x g (h * k) - x g h = 0 at h0
    have e : g' • x h k + x g (h * k) - (x g h + x (g * h) k) = 0 := by
      rw [← h0]
      abel
    exact congrArg Additive.toMul (sub_eq_zero.mp e).symm
  have ann : ∃ (m : ℕ) (b : D → Lˣ), IsLocallyConstant b ∧
      ∀ g h : D, (w g h) ^ (2 ^ m : ℕ) = b g * (g.val • b h) / b (g * h) := by
    obtain ⟨b, hb, eb⟩ := bx
    refine ⟨1, fun g => Additive.toMul (b g : Additive Lˣ),
      hb.comp fun a => Additive.toMul (a : Additive Lˣ), fun g h => ?_⟩
    rw [pow_one, pow_two]
    exact (congrArg Additive.toMul (eb g h)).symm
  have pull : ∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧
      ∀ g h, Units.map j.toMonoidHom (w (ρ g) (ρ h) ^ 1) = c g * (g • c h) / c (g * h) := by
    obtain ⟨c, hc, ec⟩ := px
    refine ⟨fun g => Additive.toMul (c g : Additive Mˣ),
      hc.comp fun a => Additive.toMul (a : Additive Mˣ), fun g h => ?_⟩
    rw [pow_one]
    exact (congrArg Additive.toMul (ec g h)).symm
  obtain ⟨b, hb, eb⟩ := (adic_multiplicative_order F L p (primeAbove L p) hodd prime lies M j hj
    ρ ρc act w cw hw ann 1).mp pull
  refine ⟨fun g => Additive.ofMul (b g), hb.comp fun a => Additive.ofMul a, fun g h => ?_⟩
  exact (congrArg Additive.ofMul ((pow_one (w g h)).symm.trans (eb g h))).symm

theorem infinite_comparison (v : InfinitePlace F) :
    ∃ P : DecompositionComparison F L (.inr v),
      ∃ f, ExtendsEmbedding (k := v.Completion) (algebraMap F v.Completion) f ∧
        InducedBy (k := v.Completion) P.loc f := by
  let ε := closureEquiv F L
  let T := galoisTransport F L
  have Tc : Continuous T := continuous_galoisTransport F L
  obtain ⟨ι, hιe, hιm⟩ := embeddingAbove_spec L v
  obtain ⟨f₀, hf₀, hdec⟩ := archimedean_embedding v ι hιm
  let A := AlgebraicClosure v.Completion
  let f : AlgebraicClosure F →+* A := f₀.comp (ε.symm : AlgebraicClosure F →+* L)
  have hf : ExtendsEmbedding (algebraMap F v.Completion) f := fun x => by
    change f₀ (ε.symm (algebraMap F (AlgebraicClosure F) x)) = _
    rw [AlgEquiv.commutes]
    exact hf₀ x
  obtain ⟨s, hs, -⟩ := fieldLocalization F v.Completion _ f hf
  have hD : decomposition L (.inr v) = infiniteDecomposition L ι := by
    change (embeddingAbove L v).elim ⊤ (infiniteDecomposition L) = _
    rw [hιe]
    rfl
  have act : ∀ (g : Gal(A/v.Completion)) (z : L), f₀ (T (s.res g) z) = g (f₀ z) :=
      fun g z => by
    let σ : Gal(AlgebraicClosure F/F) := s.res g
    have h : f (σ (ε z)) = g (f (ε z)) := hs.1 g (ε z)
    change f₀ (ε.symm (σ (ε z))) = g (f₀ (ε.symm (ε z))) at h
    rw [AlgEquiv.symm_apply_apply] at h
    exact h
  have mem : ∀ g, (T.toMonoidHom.comp s.res) g ∈ decomposition L (.inr v) := fun g => by
    rw [hD]
    exact hdec g (T (s.res g)) (act g)
  let ψ := (T.toMonoidHom.comp s.res).codRestrict (decomposition L (.inr v)) mem
  let coeff : Additive Lˣ →+ Additive Aˣ := (Units.map f₀.toMonoidHom).toAdditive
  let P : DecompositionComparison F L (.inr v) :=
    { loc := s
      group := ψ
      continuous := (Tc.comp s.continuous).subtype_mk mem
      coeff := coeff
      equivariant := fun g a => by
        exact Additive.toMul.injective (Units.ext (act g _))
      res_comm := fun _ => rfl
      incl_comm := fun a => by
        apply unitValue_injective (K := v.Completion)
        refine Eq.trans ?_ (hs.2 _).symm
        change f₀ (Additive.toMul (a : Additive Lˣ)).val =
          f₀ (ε.symm (ε (Additive.toMul (a : Additive Lˣ)).val))
        rw [AlgEquiv.symm_apply_apply] }
  exact ⟨P, f, hf, hs⟩

theorem phase_on_decomposition :
    ∃ F₀ : RelativeGroup (B0198.Moment.localL F L) →+ Circle,
      ∀ z : relativeCycles (B0198.Moment.localL F L), Supported (oddPlaces F) z →
        F₀ (QuotientAddGroup.mk z) = halfCount z := by
  choose P hP hinj using finite_comparison F L
  choose Q hQ using infinite_comparison F L
  let comparison : ∀ v : B0198.Arithmetic.Place F, DecompositionComparison F L v :=
    fun v => match v with
      | .inl p => P p
      | .inr v => Q v
  let r' : Localizations F := fun v => (comparison v).loc
  have hr' : Compatible r' := ⟨hP, hQ⟩
  let φ : LocalizationMorphism (B0198.Moment.localL F L) r' :=
    { group := (galoisTransport F L).toMonoidHom
      continuous := continuous_galoisTransport F L
      coeff := closureUnits F L
      equivariant := fun g a => by
        apply Additive.toMul.injective
        apply Units.ext
        exact galoisTransport_apply g _
      localGroup := fun v => (comparison v).group
      localContinuous := fun v => (comparison v).continuous
      localCoeff := fun v => (comparison v).coeff
      localEquivariant := fun v => (comparison v).equivariant
      res_comm := fun v => (comparison v).res_comm
      incl_comm := fun v => (comparison v).incl_comm }
  obtain ⟨F', hF', -⟩ := numberFieldPhase F r' hr'
  have inj : ∀ v ∈ oddPlaces F, ∀ x : (decompositionModule F L v).Two,
      (decompositionModule F L v).Continuous₂ x → (decompositionModule F L v).d₂ x = 0 →
      IsBoundary (x + x) → IsBoundary (φ.localPull v x) → IsBoundary x := by
    rintro (p | v) hv
    · exact hinj p hv
    · exact hv.elim
  refine ⟨F'.comp φ.relativeMap, fun z hz => ?_⟩
  change F' (QuotientAddGroup.mk (φ.cycleMap z)) = _
  rw [hF' _ (φ.supported_cycleMap hz), φ.halfCount_cycleMap inj hz]

end B0198.Moment.Local
