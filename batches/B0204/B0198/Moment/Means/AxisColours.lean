module

public import B0198.Moment.Means.TameDecomposition
public import B0198.Moment.Means.DecompositionColours
public import B0198.Moment.Means.InfiniteDecomposition
public import B0198.Moment.Means.CharacterCount
public import B0198.Moment.Means.ControlSections

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open B0198.RamifiedCharacters (Binary Extension idealClassModSquares primeIntegralIdeal)

variable {D : Datum}

abbrev EndpointColour (fr : CubeFrame D) (J : ℕ) (N : PrimeIdeal D.F → ℕ) : Type :=
  Fin J × UnramifiedCharacters D.L (enlargedSet D) × Extension (PrefixRing D fr.d.lattice fr.k) ×
    ({g // g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))} →
      Extension (PrefixRing D fr.d.lattice fr.k)) ×
    ((p : {p // p ∈ enlargedSet D}) → Fin (N p.1)) ×
    ((v : InfinitePlace D.F) → decomposition D.L (.inr v) →
      Extension (PrefixRing D fr.d.lattice fr.k)) ×
    ({q // q ∈ fr.inactive} →
      Extension (PrefixRing D fr.d.lattice fr.k) × Extension (PrefixRing D fr.d.lattice fr.k)) ×
    (Fin fr.k → (Extension (PrefixRing D fr.d.lattice fr.k) ×
      Extension (PrefixRing D fr.d.lattice fr.k)) × (Extension (PrefixRing D fr.d.lattice fr.k) ×
        Extension (PrefixRing D fr.d.lattice fr.k)))

def oldColourType (K : IntermediateField D.F D.L) [NumberField K] (Ξ : Type) [AddCommGroup Ξ]
    (p : PrimeIdeal D.F) : Type :=
  (Gal(K/D.F) → Ξ) × ((Ξ →+ ZMod 2) →
    𝓞 K ⧸ ((primeAbove D.L p).under (𝓞 K)) ^ (2 * Module.finrank ℚ K + 2))

theorem under_primeAbove_ne_bot (K : IntermediateField D.F D.L) [NumberField K]
    (p : PrimeIdeal D.F) : (primeAbove D.L p).under (𝓞 K) ≠ ⊥ :=
  (primeBelow K p).ne_bot

theorem endpointSection_zero (fr : CubeFrame D) (s : Residue D fr.d.lattice 1)
    (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k) (e : PrimeIdeal D.F) :
    IsEndpointSection fr s P f e e 0 0 := by
  refine ⟨IsLocallyConstant.const 0, fun g h => ?_, fun g => ?_, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun h => absurd rfl h⟩
  · simp only [Pi.zero_apply, extensionAction_zero, add_zero]
  · simp only [Pi.zero_apply, Prod.snd_zero, twistDifference, sub_self, add_zero]

theorem exists_axisColours (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (fr : CubeFrame D) (hk : 0 < fr.k)
    {P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : Set Gal(D.L/D.F)}
    {f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : PrefixProblem fr.d E P (fun i => twistDifference fr.d (P i).1 (P i).2) f)
    (hP : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D)
    (s : Residue D fr.d.lattice 1) {ι : Type} (π : ι → Option (PrimeIdeal D.F))
    {J : ℕ} {N : PrimeIdeal D.F → ℕ}
    (hJ : ∀ [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)],
      Nat.card (ClassGroup (𝓞 (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2)
        f)) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 (prefixField fr.d
          (fun i => twistDifference fr.d (P i).1 (P i).2) f)) →* _).range) ≤ J)
    (hN : ∀ [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)],
      ∀ p ∈ enlargedSet D,
        Finite (oldColourType (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)
          (Extension (PrefixRing D fr.d.lattice fr.k)) p) ∧
        Nat.card (oldColourType (prefixField fr.d
          (fun i => twistDifference fr.d (P i).1 (P i).2) f)
          (Extension (PrefixRing D fr.d.lattice fr.k)) p) ≤ N p) :
    ∃ (Zs : ι → Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
      (col : ι → EndpointColour fr J N),
      (∀ a r e e', π a = some e → π r = some e' → e ≠ e' →
        e ∉ enlargedSet D → (∀ i, e ≠ (P i).1 ∧ e ≠ (P i).2) →
        e' ∉ enlargedSet D → (∀ i, e' ≠ (P i).1 ∧ e' ≠ (P i).2) →
        IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e →
        IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e' →
        col a = col r →
        ∃ e₀ θ, IsEndpointSection fr s P f e₀ e θ (Zs a) ∧
          IsEndpointSection fr s P f e₀ e' θ (Zs r) ∧ AgreeLocally fr P e₀ (Zs a) (Zs r)) ∧
      ∃ primeReps : Finset (PrimeIdeal D.F), primeReps.card ≤ J ∧
        ∀ a e, π a = some e → e ∉ enlargedSet D → (∀ i, e ≠ (P i).1 ∧ e ≠ (P i).2) →
          IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e →
          ∃ e₀ ∈ primeReps, (∃ a', π a' = some e₀) ∧
            ∃ θ, IsEndpointSection fr s P f e₀ e θ (Zs a) := by
  classical
  set η : Fin fr.k → Gal(D.L/D.F) → ZMod 2 := fun i => twistDifference fr.d (P i).1 (P i).2
    with hηdef
  have hη : ∀ i g h, η i (g * h) = η i g + η i h :=
    fun i => twistDifference_mul hsec hbig fr.d (hP i).1 (hP i).2
  have hηl : ∀ i, IsLocallyConstant (η i) :=
    fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP i).1 (hP i).2
  set K := prefixField fr.d η f with hK
  have : FiniteDimensional D.F K := finiteDimensional_prefixField fr.d η hη hηl f hf.2.1 hf.1
  have : NumberField K := numberField_intermediateField K
  have : IsGalois D.F K := isGalois_prefixField fr.d η hη hηl f hf.2.1 hf.1
  have : Finite (Residue D fr.d.lattice 1) := residue_finite (lowLattice_isStable fr.d)
  let Ξ := Extension (PrefixRing D fr.d.lattice fr.k)
  let Good : PrimeIdeal D.F → Prop := fun e => (∃ a, π a = some e) ∧ e ∉ enlargedSet D ∧
    (∀ i, e ≠ (P i).1 ∧ e ≠ (P i).2) ∧ IsSplitIn K e
  let cls : PrimeIdeal D.F → ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* _).range :=
    fun e => idealClassModSquares (primeIntegralIdeal (primeBelow K e))
  let classRep : (ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* _).range) →
      PrimeIdeal D.F := fun c =>
    if h : ∃ e₀, Good e₀ ∧ cls e₀ = c then h.choose else (P ⟨0, hk⟩).1
  let primeRep : PrimeIdeal D.F → PrimeIdeal D.F := fun e => classRep (cls e)
  have hreference : ∀ e, Good e → Good (primeRep e) ∧ cls (primeRep e) = cls e := by
    intro e he
    have h : ∃ e₀, Good e₀ ∧ cls e₀ = cls e := ⟨e, he, rfl⟩
    simp only [primeRep, classRep]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  have hreference_eq : ∀ e e', cls e = cls e' → primeRep e = primeRep e' := by
    intro e e' h
    simp only [primeRep, h]
  let act : Gal(D.L/D.F) → Ξ →+ Ξ := fun g =>
    { toFun := extensionAction fr.d η f g
      map_zero' := extensionAction_zero fr.d η f g
      map_add' := extensionAction_add fr.d η f g }
  let IsCoc : (Gal(D.L/D.F) → Ξ) → Prop := fun Y =>
    IsLocallyConstant Y ∧ ∀ g h, Y (g * h) = Y g + act g (Y h)
  have hdata : ∀ e : PrimeIdeal D.F, ∃ (θ : UnramifiedCharacters D.L (enlargedSet D))
      (Y : Gal(D.L/D.F) → Ξ), IsCoc Y ∧
        (Good e → IsEndpointSection fr s P f (primeRep e) e θ.1 Y) := by
    intro e
    by_cases he : Good e
    · obtain ⟨hga, hcl⟩ := hreference e he
      by_cases h0 : primeRep e = e
      · refine ⟨⟨0, IsLocallyConstant.const 0, fun g h => by simp, fun _ _ _ _ => rfl⟩, 0,
          ⟨IsLocallyConstant.const 0, fun g h => ?_⟩, fun _ => ?_⟩
        · simp only [Pi.zero_apply, map_zero, add_zero]
        · rw [h0]
          exact endpointSection_zero fr s P f e
      · obtain ⟨θ, Y, hY, hθa, hθl, hθi⟩ := exists_endpointSection hsec hbig htame fr hk hf hP s
          hga.2.1 he.2.1 h0 hga.2.2.2 he.2.2.2 hcl
        exact ⟨⟨θ, hθl, hθa, hθi⟩, Y, ⟨hY.1, hY.2.1⟩, fun _ => hY⟩
    · refine ⟨⟨0, IsLocallyConstant.const 0, fun g h => by simp, fun _ _ _ _ => rfl⟩, 0,
        ⟨IsLocallyConstant.const 0, fun g h => ?_⟩, fun h => absurd h he⟩
      simp only [Pi.zero_apply, map_zero, add_zero]
  choose θf Yf hcoc hsecf using hdata
  have hact : ∀ g ∈ K.fixingSubgroup, ∀ x, act g x = x := fun g hg x =>
    extensionAction_of_mem_fixingSubgroup fr.d η hη hηl f hf.2.1 hf.1 hg x
  have hold : ∀ p : PrimeIdeal D.F,
      ∃ κ : {Y : Gal(D.L/D.F) → Ξ // IsCoc Y} → oldColourType K Ξ p,
      ∀ Y Y', κ Y = κ Y' → ∀ g ∈ decomposition D.L (.inl p), Y.1 g = Y'.1 g := by
    intro p
    obtain ⟨hP₀, -⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
    obtain ⟨κ', hκ'⟩ := exists_decompositionColour K (primeAbove D.L p) hP₀
      (under_primeAbove_ne_bot K p) act hact
    exact ⟨κ', fun Y Y' h g hg => hκ' Y Y' h g hg⟩
  choose κ hκ using hold
  have hcard := hJ
  have : Finite (ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* _).range) :=
    inferInstance
  let clsIdx : (ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* _).range) → Fin J :=
    fun c => Fin.castLE hcard (Finite.equivFin _ c)
  have hclsIdx : Function.Injective clsIdx := fun c c' h =>
    (Finite.equivFin _).injective (Fin.castLE_injective hcard h)
  let oldIdx : (p : {p // p ∈ enlargedSet D}) → oldColourType K Ξ p.1 → Fin (N p.1) :=
    fun p c => by
      have := (hN p.1 p.2).1
      exact Fin.castLE (hN p.1 p.2).2 (Finite.equivFin _ c)
  have holdIdx : ∀ p c c', oldIdx p c = oldIdx p c' → c = c' := by
    intro p c c' h
    have := (hN p.1 p.2).1
    exact (Finite.equivFin _).injective (Fin.castLE_injective (hN p.1 p.2).2 h)
  let Zs : ι → Gal(D.L/D.F) → Ξ := fun a => match π a with
    | some e => Yf e
    | none => 0
  let colE : PrimeIdeal D.F → EndpointColour fr J N := fun e =>
    (clsIdx (cls e), θf e, Yf e (selTau D.L (primeRep e)), fun g => Yf e g.1,
      fun p => oldIdx p (κ p.1 ⟨Yf e, hcoc e⟩), fun v g => Yf e g.1,
      fun q => (Yf e (selTau D.L q.1), Yf e (selPhi D.L q.1)),
      fun i => ((Yf e (selTau D.L (P i).1), Yf e (selPhi D.L (P i).1)),
        (Yf e (selTau D.L (P i).2), Yf e (selPhi D.L (P i).2))))
  let col : ι → EndpointColour fr J N := fun a => match π a with
    | some e => colE e
    | none => colE (P ⟨0, hk⟩).1
  have : Fintype (ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* _).range) :=
    Fintype.ofFinite _
  refine ⟨Zs, col, ?_, Finset.univ.image classRep, ?_, ?_⟩
  rotate_left
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  · intro a e ha he heP hse
    have hGe : Good e := ⟨⟨a, ha⟩, he, heP, hse⟩
    have hZa : Zs a = Yf e := by simp only [Zs, ha]
    rw [hZa]
    exact ⟨primeRep e, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hreference e hGe).1.1,
      (θf e).1, hsecf e hGe⟩
  intro a r e e' ha hr hne he heP he' he'P hse hse' hcol
  have hZa : Zs a = Yf e := by simp only [Zs, ha]
  have hZr : Zs r = Yf e' := by simp only [Zs, hr]
  have hca : col a = colE e := by simp only [col, ha]
  have hcr : col r = colE e' := by simp only [col, hr]
  rw [hca, hcr] at hcol
  rw [hZa, hZr]
  simp only [colE, Prod.mk.injEq] at hcol
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := hcol
  have hGe : Good e := ⟨⟨a, ha⟩, he, heP, hse⟩
  have hGe' : Good e' := ⟨⟨r, hr⟩, he', he'P, hse'⟩
  have hcl : cls e = cls e' := hclsIdx hc1
  have han : primeRep e = primeRep e' := hreference_eq e e' hcl
  set e₀ := primeRep e with he₀
  have hY := hsecf e hGe
  have hY' := hsecf e' hGe'
  rw [← han] at hY' hc3
  have hθ : (θf e).1 = (θf e').1 := congrArg Subtype.val hc2
  have hG₀ : Good e₀ := (hreference e hGe).1
  have hne₀ : e ≠ e₀ := by
    intro h
    have h0 : Yf e = 0 := funext (hY.2.2.2.2.1 h)
    have h1 : e' ≠ e₀ := fun h' => hne (h.trans h'.symm)
    have h2 := (hY'.2.2.2.2.2 h1).2
    rw [h0] at hc3
    have h3 : (Yf e' (selTau D.L e₀)).2.2 = 0 := by rw [← hc3]; rfl
    rw [h2] at h3
    exact one_ne_zero h3
  have hne₀' : e' ≠ e₀ := by
    intro h
    have h0 : Yf e' = 0 := funext (hY'.2.2.2.2.1 h)
    have h2 := (hY.2.2.2.2.2 hne₀).2
    rw [h0] at hc3
    have h3 : (Yf e (selTau D.L e₀)).2.2 = 0 := by rw [hc3]; rfl
    rw [h2] at h3
    exact one_ne_zero h3
  refine ⟨e₀, (θf e).1, hY, hθ ▸ hY', ?_, ?_, ?_⟩
  · intro g hg
    exact congrFun hc4 ⟨g, hg⟩
  · have hcocY := hcoc e
    have hcocY' := hcoc e'
    have hold' : ∀ p ∈ enlargedSet D, ∀ g ∈ decomposition D.L (.inl p), Yf e g = Yf e' g := by
      intro p hp g hg
      have h := congrFun hc5 ⟨p, hp⟩
      exact hκ p ⟨Yf e, hcocY⟩ ⟨Yf e', hcocY'⟩ (holdIdx ⟨p, hp⟩ _ _ h) g hg
    have htame' : ∀ q, q ∉ enlargedSet D → Yf e (selTau D.L q) = Yf e' (selTau D.L q) →
        Yf e (selPhi D.L q) = Yf e' (selPhi D.L q) →
        ∀ g ∈ decomposition D.L (.inl q), Yf e g = Yf e' g := fun q hq h1 h2 =>
      eq_on_decomposition_of_tame hsec hbig htame fr.d hk hf hP hq hcocY.1 hcocY'.1 hcocY.2
        hcocY'.2 h1 h2
    rintro v (hv | ⟨q, hq, rfl⟩ | ⟨i, hv | hv⟩) g hg
    · cases v with
      | inl p => exact hold' p hv g hg
      | inr w => exact congrFun (congrFun hc6 w) ⟨g, hg⟩
    · by_cases hqS : q ∈ enlargedSet D
      · exact hold' q hqS g hg
      · have h := congrFun hc7 ⟨q, hq⟩
        simp only [Prod.mk.injEq] at h
        exact htame' q hqS h.1 h.2 g hg
    · subst hv
      have h := congrFun hc8 i
      simp only [Prod.mk.injEq] at h
      exact htame' _ (hP i).1 h.1.1 h.1.2 g hg
    · subst hv
      have h := congrFun hc8 i
      simp only [Prod.mk.injEq] at h
      exact htame' _ (hP i).2 h.2.1 h.2.2 g hg
  · exact primeRep_agree hsec hbig htame fr hk hf hP hY (hθ ▸ hY') hG₀.2.1 hG₀.2.2.1 hc3

end B0198.Moment.Means
