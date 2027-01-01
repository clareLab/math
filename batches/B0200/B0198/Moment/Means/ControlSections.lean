module

public import B0198.Moment.Means.BoxHypothesis
public import B0198.Moment.Means.CandidateCount
public import B0198.Moment.Means.PrimeChoices
public import B0198.Moment.Arith.Conditions

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem latticePairing_add_right (hT : IsStableLattice D.ρ T) (x y y' : Lat D T) :
    latticePairing hT x (y + y') = latticePairing hT x y + latticePairing hT x y' := by
  apply PadicInt.ext
  simp only [PadicInt.coe_add, latticePairing_coe, AddSubgroup.coe_add, map_add, mul_add]

theorem betaResidue_add_right (hT : IsStableLattice D.ρ T) (s t t' : Residue D T 1) :
    betaResidue D T s (t + t') = betaResidue D T s t + betaResidue D T s t' := by
  induction s using QuotientAddGroup.induction_on with
  | H x =>
  induction t using QuotientAddGroup.induction_on with
  | H y =>
  induction t' using QuotientAddGroup.induction_on with
  | H y' =>
  rw [← QuotientAddGroup.mk_add]
  change betaResidue D T (toResidue D T 1 x) (toResidue D T 1 (y + y')) =
    betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y) +
      betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y')
  rw [betaResidue_mk hT, betaResidue_mk hT, betaResidue_mk hT, latticePairing_add_right, map_add]

theorem prefixPairing_add_right (hT : IsStableLattice D.ρ T) {k : ℕ} (s t t' : PrefixRing D T k) :
    prefixPairing D T s (t + t') = prefixPairing D T s t + prefixPairing D T s t' := by
  unfold prefixPairing
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => betaResidue_add_right hT _ _ _

theorem prefixAction_add (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (t t' : PrefixRing D T k) :
    prefixAction D T η g (t + t') = prefixAction D T η g t + prefixAction D T η g t' := by
  funext e
  exact residueAction_add hT 1 g _ _

theorem extensionAction_add (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) (g : Gal(D.L/D.F))
    (x y : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f g (x + y) = extensionAction d η f g x + extensionAction d η f g y := by
  have hs := lowLattice_stable d
  have hT := lowLattice_isStable d
  unfold extensionAction
  simp only [Prod.fst_add, Prod.snd_add, prefixAction_add hs, prefixPairing_add_right hT,
    Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    ring
  · simp only
    have h : (x.2.2 + y.2.2) • f g = x.2.2 • f g + y.2.2 • f g :=
      add_smul (R := B0198.RamifiedCharacters.Binary) (M := PrefixRing D d.lattice k) _ _ _
    rw [h]
    abel

theorem extensionAction_sub (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) (g : Gal(D.L/D.F))
    (x y : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f g (x - y) = extensionAction d η f g x - extensionAction d η f g y := by
  rw [eq_sub_iff_add_eq, ← extensionAction_add, sub_add_cancel]

theorem neg_endpointValue {k : ℕ} (s : Residue D T 1) :
    -((Pi.single 0 s : PrefixRing D T k), (1 : ZMod 2)) = (Pi.single 0 s, 1) := by
  refine Prod.ext ?_ rfl
  funext e
  simp only [Prod.fst_neg, Pi.neg_apply]
  exact neg_eq_iff_add_eq_zero.mpr (residue_add_self _)

def IsEndpointSection (fr : CubeFrame D) (s : Residue D fr.d.lattice 1)
    (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k) (e₀ e : PrimeIdeal D.F)
    (θ : Gal(D.L/D.F) → ZMod 2)
    (Y : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)) :
    Prop :=
  IsLocallyConstant Y ∧
  (∀ g h, Y (g * h) = Y g +
    extensionAction fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f g (Y h)) ∧
  (∀ g, (Y g).2.2 = twistDifference fr.d e₀ e g + θ g) ∧
  (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) → q ≠ e₀ →
    q ≠ e → ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Y g = 0) ∧
  (e = e₀ → ∀ g, Y g = 0) ∧
  (e ≠ e₀ → (Y (selTau D.L e)).2 = (Pi.single 0 s, 1) ∧
    (Y (selTau D.L e₀)).2 = (Pi.single 0 s, 1))

def AgreeLocally (fr : CubeFrame D) (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
    (e₀ : PrimeIdeal D.F)
    (Y Y' : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)) :
    Prop :=
  (∀ g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)), Y g = Y' g) ∧
  (∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ p ∈ fr.inactive, v = .inl p) ∨
      ∃ i, v = .inl (P i).1 ∨ v = .inl (P i).2) → ∀ g ∈ decomposition D.L v, Y g = Y' g) ∧
  ∀ g ∈ (primeAbove D.L e₀).inertia Gal(D.L/D.F), Y g = Y' g

theorem isControl_sub (fr : CubeFrame D) (s : Residue D fr.d.lattice 1)
    (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k) {e₀ e e' : PrimeIdeal D.F}
    {Y Y' : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)}
    {θ : Gal(D.L/D.F) → ZMod 2}
    (hY : IsEndpointSection fr s P f e₀ e θ Y) (hY' : IsEndpointSection fr s P f e₀ e' θ Y')
    (hagree : AgreeLocally fr P e₀ Y Y') (hee' : e ≠ e')
    (he : e ∉ enlargedSet D) (he₂ : (2 : 𝓞 D.F) ∉ e.asIdeal)
    (heP : ∀ i, e ≠ (P i).1 ∧ e ≠ (P i).2)
    (he' : e' ∉ enlargedSet D) (he₂' : (2 : 𝓞 D.F) ∉ e'.asIdeal)
    (heP' : ∀ i, e' ≠ (P i).1 ∧ e' ≠ (P i).2) :
    fr.IsControl P f e e' s (Y' - Y) := by
  obtain ⟨hl, hc, hlast, hin, hzero, htau⟩ := hY
  obtain ⟨hl', hc', hlast', hin', hzero', htau'⟩ := hY'
  obtain ⟨hsep, hdec, hreference⟩ := hagree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsLocallyConstant.comp₂ hl' hl fun a b => a - b
  · intro g h
    simp only [Pi.sub_apply, hc, hc', extensionAction_sub]
    abel
  · intro g
    simp only [Pi.sub_apply, Prod.snd_sub, hlast, hlast', twistDifference]
    ring
  · intro g hg
    simp only [Pi.sub_apply, hsep g hg, sub_self]
  · intro v hv g hg
    simp only [Pi.sub_apply, hdec v hv g hg, sub_self]
  · intro q hq _ hqP hqe hqe' g hg
    simp only [Pi.sub_apply]
    by_cases hq0 : q = e₀
    · subst hq0
      rw [hreference g hg, sub_self]
    · rw [hin q hq hqP hq0 hqe g hg, hin' q hq hqP hq0 hqe' g hg, sub_self]
  · simp only [Pi.sub_apply, Prod.snd_sub]
    by_cases h0 : e = e₀
    · subst h0
      rw [hzero rfl, (htau' (Ne.symm hee')).2, Prod.snd_zero, sub_zero]
    · have hτ := (selTau_spec (L := D.L) e he₂).1
      rw [hin' e he heP h0 hee' _ hτ, (htau h0).1, Prod.snd_zero, zero_sub,
        neg_endpointValue]
  · simp only [Pi.sub_apply, Prod.snd_sub]
    by_cases h0 : e' = e₀
    · subst h0
      rw [hzero' rfl, (htau hee').2, Prod.snd_zero, zero_sub, neg_endpointValue]
    · have hτ := (selTau_spec (L := D.L) e' he₂').1
      rw [hin e' he' heP' h0 (Ne.symm hee') _ hτ, (htau' h0).1, Prod.snd_zero,
        sub_zero]

theorem odd_of_not_mem_enlargedSet (hbig : Arith.IsEnlargedAll) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h =>
  hp ((hbig D).1 (D.dyadic p h))

theorem corner_facts (fr : CubeFrame D) (spec : Specification fr) {t₀ t₁ : ActiveTuple fr.k D.F}
    (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) (ε : Bool) :
    let e := if ε then t₁.2.1 else t₀.2.1
    e ∉ enlargedSet D ∧ e ∉ fr.inactive ∧ ∀ i, e ≠ t₀.1 i ∧ e ≠ t₁.1 i := by
  intro e
  have hne : ∀ (δ : Bool) (P Q : Position fr), P ≠ Q →
      fr.primeAt (cubeCorner t₀ t₁ (fun _ => δ, ε, false)) P ≠
        fr.primeAt (cubeCorner t₀ t₁ (fun _ => δ, ε, false)) Q :=
    fun δ P Q h he => h ((hall _).1.2.2.2.1 he)
  have hc : ∀ δ : Bool,
      fr.primeAt (cubeCorner t₀ t₁ (fun _ => δ, ε, false)) (.inr (.inr false)) = e := by
    intro δ
    cases ε <;> rfl
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have h : e ∈ candidates D fr.k fr.X fr.recordA := (hall (fun _ => false, ε, false)).1.2.1
    exact h.1
  · intro hm
    have h := hne false (.inl ⟨e, hm⟩) (.inr (.inr false)) (by simp)
    rw [hc false] at h
    exact h rfl
  · intro hm
    have h := hne false (.inr (.inl i)) (.inr (.inr false)) (by simp)
    rw [hc false] at h
    exact h hm.symm
  · intro hm
    have h := hne true (.inr (.inl i)) (.inr (.inr false)) (by simp)
    rw [hc true] at h
    exact h hm.symm

theorem corner_facts_second (fr : CubeFrame D) (spec : Specification fr)
    {t₀ t₁ : ActiveTuple fr.k D.F} (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (ε : Bool) :
    let e := if ε then t₁.2.2 else t₀.2.2
    e ∉ enlargedSet D ∧ e ∉ fr.inactive ∧ ∀ i, e ≠ t₀.1 i ∧ e ≠ t₁.1 i := by
  intro e
  have hne : ∀ (δ : Bool) (P Q : Position fr), P ≠ Q →
      fr.primeAt (cubeCorner t₀ t₁ (fun _ => δ, false, ε)) P ≠
        fr.primeAt (cubeCorner t₀ t₁ (fun _ => δ, false, ε)) Q :=
    fun δ P Q h he => h ((hall _).1.2.2.2.1 he)
  have hc : ∀ δ : Bool,
      fr.primeAt (cubeCorner t₀ t₁ (fun _ => δ, false, ε)) (.inr (.inr true)) = e := by
    intro δ
    cases ε <;> rfl
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have h : e ∈ candidates D fr.k fr.X fr.recordB := (hall (fun _ => false, false, ε)).1.2.2.1
    exact h.1
  · intro hm
    have h := hne false (.inl ⟨e, hm⟩) (.inr (.inr true)) (by simp)
    rw [hc false] at h
    exact h rfl
  · intro hm
    have h := hne false (.inr (.inl i)) (.inr (.inr true)) (by simp)
    rw [hc false] at h
    exact h hm.symm
  · intro hm
    have h := hne true (.inr (.inl i)) (.inr (.inr true)) (by simp)
    rw [hc true] at h
    exact h hm.symm

theorem isControlFamily_of_sections (hbig : Arith.IsEnlargedAll) (fr : CubeFrame D)
    (spec : Specification fr) {C E : Type}
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hsec : ∀ (x y : Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier)
      (t₀ t₁ : ActiveTuple fr.k D.F), apart fr.prefixAxes x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → fr.tupleAt x a b = some t₀ →
      fr.tupleAt y r s = some t₁ → (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) →
      ∃ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
        (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f ∧
      (∃ e₀ θ, IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₀.2.1 θ (Zf x y a) ∧
        IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₁.2.1 θ (Zf x y r) ∧
        AgreeLocally fr (fun i => (t₀.1 i, t₁.1 i)) e₀ (Zf x y a) (Zf x y r)) ∧
      ∃ e₀ θ Y Y', IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.2)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₀.2.2 θ Y ∧
        IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.2)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₁.2.2 θ Y' ∧
        AgreeLocally fr (fun i => (t₀.1 i, t₁.1 i)) e₀ Y Y') :
    IsControlFamily fr spec c d Zf := by
  intro x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall
  obtain ⟨f, hf, ⟨e₀, θ, hY, hY', hag⟩, e₀', θ', Y, Y', hW, hW', hag'⟩ :=
    hsec x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall
  have hpad : ∀ e : GridRecord D fr.k, ∃ π, IsPaddingList D fr.k fr.X e π :=
    fun e => exists_padding fr.k fr.X e
  rw [tupleAt_eq_some_iff] at h₀ h₁
  have hne₁ : t₀.2.1 ≠ t₁.2.1 := fun h => har (padding_injective (hpad _) h₀.2.1 (h ▸ h₁.2.1))
  have hne₂ : t₀.2.2 ≠ t₁.2.2 := fun h => hbs (padding_injective (hpad _) h₀.2.2 (h ▸ h₁.2.2))
  have hA0 : t₀.2.1 ∉ enlargedSet D ∧ t₀.2.1 ∉ fr.inactive ∧
      ∀ i, t₀.2.1 ≠ t₀.1 i ∧ t₀.2.1 ≠ t₁.1 i := corner_facts fr spec hall false
  have hA1 : t₁.2.1 ∉ enlargedSet D ∧ t₁.2.1 ∉ fr.inactive ∧
      ∀ i, t₁.2.1 ≠ t₀.1 i ∧ t₁.2.1 ≠ t₁.1 i := corner_facts fr spec hall true
  have hB0 : t₀.2.2 ∉ enlargedSet D ∧ t₀.2.2 ∉ fr.inactive ∧
      ∀ i, t₀.2.2 ≠ t₀.1 i ∧ t₀.2.2 ≠ t₁.1 i := corner_facts_second fr spec hall false
  have hB1 : t₁.2.2 ∉ enlargedSet D ∧ t₁.2.2 ∉ fr.inactive ∧
      ∀ i, t₁.2.2 ≠ t₀.1 i ∧ t₁.2.2 ≠ t₁.1 i := corner_facts_second fr spec hall true
  refine ⟨f, hf, ?_, Y' - Y, ?_⟩
  · exact isControl_sub fr _ _ f hY hY' hag hne₁ hA0.1 (odd_of_not_mem_enlargedSet hbig hA0.1)
      hA0.2.2 hA1.1 (odd_of_not_mem_enlargedSet hbig hA1.1) hA1.2.2
  · exact isControl_sub fr _ _ f hW hW' hag' hne₂ hB0.1 (odd_of_not_mem_enlargedSet hbig hB0.1)
      hB0.2.2 hB1.1 (odd_of_not_mem_enlargedSet hbig hB1.1) hB1.2.2

theorem prefix_ne_of_apart (fr : CubeFrame D) {x y : Points fr.prefixAxes}
    {a r : fr.axisA.carrier} {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple fr.k D.F}
    (hxy : apart fr.prefixAxes x y) (h₀ : fr.tupleAt x a b = some t₀)
    (h₁ : fr.tupleAt y r s = some t₁) (i : Fin fr.k) : t₀.1 i ≠ t₁.1 i := by
  rw [tupleAt_eq_some_iff] at h₀ h₁
  have hap := (apart_axisList_iff fr.k _ x y).mp hxy i
  intro h
  have e₀ : padding D fr.k fr.X (fr.prefixRecords i) (pointValue fr.k _ x i) = some (t₀.1 i) :=
    h₀.1 i
  have e₁ : padding D fr.k fr.X (fr.prefixRecords i) (pointValue fr.k _ y i) = some (t₀.1 i) :=
    h ▸ h₁.1 i
  exact hap (padding_injective (exists_padding fr.k fr.X _) e₀ e₁)


theorem isControlFamily_of_prefix_sections (hbig : Arith.IsEnlargedAll)
    (hpre : PrefixCocycleOfLiftsFixed) (fr : CubeFrame D) (spec : Specification fr) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ []) {C E : Type}
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hsec : ∀ (x y : Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier)
      (t₀ t₁ : ActiveTuple fr.k D.F), apart fr.prefixAxes x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → fr.tupleAt x a b = some t₀ →
      fr.tupleAt y r s = some t₁ → (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) →
      ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
        (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f →
      (∃ e₀ θ, IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₀.2.1 θ (Zf x y a) ∧
        IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₁.2.1 θ (Zf x y r) ∧
        AgreeLocally fr (fun i => (t₀.1 i, t₁.1 i)) e₀ (Zf x y a) (Zf x y r)) ∧
      ∃ e₀ θ Y Y', IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.2)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₀.2.2 θ Y ∧
        IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.2)
          (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₁.2.2 θ Y' ∧
        AgreeLocally fr (fun i => (t₀.1 i, t₁.1 i)) e₀ Y Y') :
    IsControlFamily fr spec c d Zf := by
  refine isControlFamily_of_sections hbig fr spec c d Zf ?_
  intro x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall
  obtain ⟨⟨f, hf, -⟩, -⟩ := hpre D fr spec t₀.1 t₁.1 t₀.2.1 t₀.2.2 hk hfirst hlifts
    (prefix_ne_of_apart fr hxy h₀ h₁) (fun ε => hall (ε, false, false))
  exact ⟨f, hf, hsec x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall f hf⟩

end B0198.Moment.Means
