module

public import B0198.Moment.Means.AxisColours

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open B0198.RamifiedCharacters (Binary Extension)

variable {D : Datum}

def defaultColour (fr : CubeFrame D) {J : ℕ} {N : PrimeIdeal D.F → ℕ} (hJ : 0 < J)
    (hN : ∀ p, 0 < N p) : EndpointColour fr J N :=
  (⟨0, hJ⟩, ⟨0, IsLocallyConstant.const 0, fun g h => by simp, fun _ _ _ _ => rfl⟩, 0,
    fun _ => 0, fun p => ⟨0, hN p.1⟩, fun _ _ => 0, fun _ => (0, 0), fun _ => ((0, 0), (0, 0)))

def HasReferenceSections (fr : CubeFrame D) (s : Residue D fr.d.lattice 1) (J : ℕ)
    (x y : Points fr.prefixAxes)
    (Z : fr.axisA.carrier → Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)) : Prop :=
  ∀ P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F,
    (∀ i, fr.prefixEntry x i = some (P i).1 ∧ fr.prefixEntry y i = some (P i).2) →
    (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) →
    (∃ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) P
      (fun i => twistDifference fr.d (P i).1 (P i).2) f) →
    ∃ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) P
      (fun i => twistDifference fr.d (P i).1 (P i).2) f ∧
      ∃ primeReps : Finset (PrimeIdeal D.F), primeReps.card ≤ J ∧
        ∀ a e, padding D fr.k fr.X fr.recordA a = some e → e ∉ enlargedSet D →
          (∀ i, e ≠ (P i).1 ∧ e ≠ (P i).2) →
          IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e →
          ∃ e₀ ∈ primeReps, (∃ a', padding D fr.k fr.X fr.recordA a' = some e₀) ∧
            ∃ θ, IsEndpointSection fr s P f e₀ e θ (Z a)

theorem exists_controlFamily (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (hpre : PrefixCocycleOfLiftsFixed) (fr : CubeFrame D)
    (spec : Specification fr) (hk : 7 ≤ fr.k) (hfirst : fr.IsFirstEligible spec.column)
    (hlifts : spec.lifts ≠ []) {J : ℕ} {N : PrimeIdeal D.F → ℕ} (hJ0 : 0 < J)
    (hN0 : ∀ p, 0 < N p)
    (hJ : ∀ (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
      (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k),
      (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) →
      PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) P
        (fun i => twistDifference fr.d (P i).1 (P i).2) f →
      ∀ [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)],
      Nat.card (ClassGroup (𝓞 (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2)
        f)) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 (prefixField fr.d
          (fun i => twistDifference fr.d (P i).1 (P i).2) f)) →* _).range) ≤ J)
    (hN : ∀ (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
      (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k),
      (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) →
      PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) P
        (fun i => twistDifference fr.d (P i).1 (P i).2) f →
      ∀ [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)],
      ∀ p ∈ enlargedSet D,
        Finite (oldColourType (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)
          (Extension (PrefixRing D fr.d.lattice fr.k)) p) ∧
        Nat.card (oldColourType (prefixField fr.d
          (fun i => twistDifference fr.d (P i).1 (P i).2) f)
          (Extension (PrefixRing D fr.d.lattice fr.k)) p) ≤ N p) :
    ∃ (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
        Extension (PrefixRing D fr.d.lattice fr.k))
      (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → EndpointColour fr J N)
      (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → EndpointColour fr J N),
      IsControlFamily fr spec c d Zf ∧
        ∀ x y, HasReferenceSections fr (fr.halfResidue spec.column.2.2.2.1) J x y (Zf x y) := by
  classical
  have hk0 : 0 < fr.k := by omega
  have hpad : ∀ e : GridRecord D fr.k, ∃ π, IsPaddingList D fr.k fr.X e π :=
    fun e => exists_padding fr.k fr.X e
  have key : ∀ x y : Points fr.prefixAxes,
      ∃ (ZA : fr.axisA.carrier → Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
        (cA : fr.axisA.carrier → EndpointColour fr J N)
        (cB : fr.axisB.carrier → EndpointColour fr J N),
      HasReferenceSections fr (fr.halfResidue spec.column.2.2.2.1) J x y ZA ∧
      ∀ (a r : fr.axisA.carrier) (b s : fr.axisB.carrier) (t₀ t₁ : ActiveTuple fr.k D.F),
        apart fr.prefixAxes x y → a ≠ r → b ≠ s → cA a = cA r → cB b = cB s →
        fr.tupleAt x a b = some t₀ → fr.tupleAt y r s = some t₁ →
        (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) →
        ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
          (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f →
        (∃ e₀ θ, IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
            (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₀.2.1 θ (ZA a) ∧
          IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.1)
            (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₁.2.1 θ (ZA r) ∧
          AgreeLocally fr (fun i => (t₀.1 i, t₁.1 i)) e₀ (ZA a) (ZA r)) ∧
        ∃ e₀ θ Y Y', IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.2)
            (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₀.2.2 θ Y ∧
          IsEndpointSection fr (fr.halfResidue spec.column.2.2.2.2)
            (fun i => (t₀.1 i, t₁.1 i)) f e₀ t₁.2.2 θ Y' ∧
          AgreeLocally fr (fun i => (t₀.1 i, t₁.1 i)) e₀ Y Y' := by
    intro x y
    by_cases hsol : ∃ (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
        (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k),
        (∀ i, fr.prefixEntry x i = some (P i).1 ∧ fr.prefixEntry y i = some (P i).2) ∧
        (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) ∧
        PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) P
          (fun i => twistDifference fr.d (P i).1 (P i).2) f
    · obtain ⟨P, f, hent, hP, hf⟩ := hsol
      have hfd : FiniteDimensional D.F
          (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) :=
        finiteDimensional_prefixField fr.d _
          (fun i => twistDifference_mul hsec hbig fr.d (hP i).1 (hP i).2)
          (fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP i).1 (hP i).2) f hf.2.1
          hf.1
      have : NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) :=
        numberField_intermediateField _
      obtain ⟨ZA, cA, hA, anc, hanc, hanc'⟩ := exists_axisColours hsec hbig htame fr hk0 hf hP
        (fr.halfResidue spec.column.2.2.2.1) (padding D fr.k fr.X fr.recordA) (hJ P f hP hf)
        (hN P f hP hf)
      obtain ⟨ZB, cB, hB, -⟩ := exists_axisColours hsec hbig htame fr hk0 hf hP
        (fr.halfResidue spec.column.2.2.2.2) (padding D fr.k fr.X fr.recordB) (hJ P f hP hf)
        (hN P f hP hf)
      refine ⟨ZA, cA, cB, ?_, ?_⟩
      · intro P' hP'e _ _
        have hPP : P' = P := funext fun i => Prod.ext
          (Option.some_injective _ (((hP'e i).1).symm.trans (hent i).1))
          (Option.some_injective _ (((hP'e i).2).symm.trans (hent i).2))
        subst hPP
        exact ⟨f, hf, anc, hanc, hanc'⟩
      intro a r b s t₀ t₁ hxy har hbs hca hcb h₀ h₁ hall f' hf'
      have hdist : ∀ i, t₀.1 i ≠ t₁.1 i := prefix_ne_of_apart fr hxy h₀ h₁
      rw [tupleAt_eq_some_iff] at h₀ h₁
      have hPe : (fun i => (t₀.1 i, t₁.1 i)) = P := by
        funext i
        refine Prod.ext ?_ ?_
        · exact Option.some_injective _ ((h₀.1 i).symm.trans (hent i).1)
        · exact Option.some_injective _ ((h₁.1 i).symm.trans (hent i).2)
      have hηe : (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) =
          fun i => twistDifference fr.d (P i).1 (P i).2 := by
        funext i
        rw [show t₀.1 i = (P i).1 from congrArg Prod.fst (congrFun hPe i),
          show t₁.1 i = (P i).2 from congrArg Prod.snd (congrFun hPe i)]
      rw [hPe, hηe] at hf'
      rw [hPe]
      have hsplit : ∀ A B, (∀ ε : Fin fr.k → Bool,
          fr.SatisfiesFixed spec (fun i => if ε i then t₁.1 i else t₀.1 i, A, B)) →
          IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) A ∧
          IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) B := by
        intro A B hc
        have h := (hpre D fr spec t₀.1 t₁.1 A B hk hfirst hlifts hdist hc).2
        rw [hPe, hηe] at h
        exact h f hf
      have huniq : f' = f := by
        have h := (hpre D fr spec t₀.1 t₁.1 t₀.2.1 t₀.2.2 hk hfirst hlifts hdist
          (fun ε => hall (ε, false, false))).1
        rw [hPe, hηe] at h
        exact h.unique hf' hf
      subst huniq
      have hs00 := hsplit t₀.2.1 t₀.2.2 (fun ε => hall (ε, false, false))
      have hs11 := hsplit t₁.2.1 t₁.2.2 (fun ε => by simpa [cubeCorner] using hall (ε, true, true))
      have hA0 := corner_facts fr spec hall false
      have hA1 := corner_facts fr spec hall true
      have hB0 := corner_facts_second fr spec hall false
      have hB1 := corner_facts_second fr spec hall true
      have hPeq : ∀ e : PrimeIdeal D.F, (∀ i, e ≠ t₀.1 i ∧ e ≠ t₁.1 i) →
          ∀ i, e ≠ (P i).1 ∧ e ≠ (P i).2 := fun e he i => by
        have e1 : t₀.1 i = (P i).1 := congrArg Prod.fst (congrFun hPe i)
        have e2 : t₁.1 i = (P i).2 := congrArg Prod.snd (congrFun hPe i)
        rw [← e1, ← e2]
        exact he i
      have hne₁ : t₀.2.1 ≠ t₁.2.1 := fun h =>
        har (padding_injective (hpad _) h₀.2.1 (h ▸ h₁.2.1))
      have hne₂ : t₀.2.2 ≠ t₁.2.2 := fun h =>
        hbs (padding_injective (hpad _) h₀.2.2 (h ▸ h₁.2.2))
      refine ⟨hA a r t₀.2.1 t₁.2.1 h₀.2.1 h₁.2.1 hne₁ hA0.1 (hPeq _ hA0.2.2) hA1.1
        (hPeq _ hA1.2.2) hs00.1 hs11.1 hca, ?_⟩
      obtain ⟨e₀, θ, hY, hY', hag⟩ := hB b s t₀.2.2 t₁.2.2 h₀.2.2 h₁.2.2 hne₂ hB0.1
        (hPeq _ hB0.2.2) hB1.1 (hPeq _ hB1.2.2) hs00.2 hs11.2 hcb
      exact ⟨e₀, θ, ZB b, ZB s, hY, hY', hag⟩
    · refine ⟨fun _ => 0, fun _ => defaultColour fr hJ0 hN0, fun _ => defaultColour fr hJ0 hN0,
        fun P' hP'e hP' hf' => absurd ⟨P', hf'.choose, hP'e, hP', hf'.choose_spec⟩ hsol, ?_⟩
      intro a r b s t₀ t₁ _ _ _ _ _ h₀ h₁ hall f' hf'
      exfalso
      apply hsol
      rw [tupleAt_eq_some_iff] at h₀ h₁
      refine ⟨fun i => (t₀.1 i, t₁.1 i), f', fun i => ⟨h₀.1 i, h₁.1 i⟩, fun i => ⟨?_, ?_⟩, hf'⟩
      · exact ((hall (fun _ => false, false, false)).1.1 i).1
      · exact ((hall (fun _ => true, false, false)).1.1 i).1
  choose ZA cA cB hanc hkey using key
  refine ⟨ZA, cA, cB, isControlFamily_of_prefix_sections hbig hpre fr spec hk hfirst hlifts cA cB
    ZA ?_, hanc⟩
  intro x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall f hf
  exact hkey x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall f hf

end B0198.Moment.Means
