module

public import B0198.Moment.Cube.CubeData
public import B0198.Moment.Cube.AlternatingPhase
public import B0198.Moment.Cube.UnramifiedEntry

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum}

theorem isBoundary_two_smul {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    [DistribMulAction G M] {z : G → G → M} (h : IsBoundary z) : IsBoundary (2 • z) := by
  obtain ⟨b, hb, e⟩ := h
  refine ⟨b + b, hb.add hb, fun g h => ?_⟩
  simp only [Pi.add_apply, smul_add, Pi.smul_apply]
  rw [← e g h, two_nsmul]
  abel

namespace CubeFrame

variable {fr : CubeFrame D}

theorem HasLocalEntry.mono {t₀ t₁ : ActiveTuple fr.k D.F}
    {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
    {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)} {v : Place D.F}
    {P P' : ((B0198.Cohomology.unitsModule D.F D.L).restrict (decomposition D.L v)).Two → Prop}
    (h : fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ v P) (hP : ∀ z, P z → P' z) :
    fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ v P' := by
  obtain ⟨Cl, hCl, hz⟩ := h
  exact ⟨Cl, hCl, fun q Tm hq => hP _ (hz q Tm hq)⟩

theorem positionPrime_not_inactive {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (y : Fin fr.k ⊕ Bool) : positionPrime t y ∉ fr.inactive := by
  intro h
  have e : fr.primeAt t (.inl ⟨_, h⟩) = fr.primeAt t (.inr y) := by
    rw [fr.primeAt_inr]
    rfl
  exact Sum.inl_ne_inr (ht.2.2.2.1 e)

theorem positionPrime_ne {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    {y y' : Fin fr.k ⊕ Bool} (h : y ≠ y') : positionPrime t y ≠ positionPrime t y' :=
  fun e => h (cornerPrime_injective ht e)

variable {t₀ t₁ : ActiveTuple fr.k D.F}
  {c : Local.Corner fr.k → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem cube_phase_of_entries (hAP : Local.AdmissiblePhase) (hRP : Statements.RelativePhase)
    (hα : Local.ConstantLocalEntryAtLevel) (hδ : Local.UnramifiedLocalEntryAtLevel)
    (hS : IsEnlargedSet D (enlargedSet D)) (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 7 ≤ fr.k) (hF : fr.IsCornerFamily t₀ t₁ c ℓ) (hne : ∀ i, t₀.1 i ≠ t₁.1 i)
    (hneA : t₀.2.1 ≠ t₁.2.1) (hneB : t₀.2.2 ≠ t₁.2.2)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2)
    (xA xB : Residue D fr.d.lattice 2)
    (hxA : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.1 = xA)
    (hxB : residueMap D fr.d.lattice (fr.k + 1) 2 ℓ.2.2.2.2 = xB)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ₁ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.1 t₁.2.1 (fr.halfResidue xA) Z₁)
    (hZ₂ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2 (fr.halfResidue xB) Z₂)
    {spec : Specification fr} (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (hc₃ : ∀ ε g, residueMap D fr.d.lattice (fr.k + 1) 3 (c ε g) =
      fr.labelledRepresentative (cubeCorner t₀ t₁ ε) 3 spec.label g)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) (hF₀ : IsHalfCountCharacter D.F D.L F₀)
    (hγ : ∀ i (lam : Bool), fr.HasLocalEntry t₀ t₁ c Z₁ Z₂
      (.inl (if lam then t₁.1 i else t₀.1 i)) fun z => IsTwoCocycle z ∧ IsBoundary z)
    (hβA : ∀ lam : Bool, fr.HasLocalEntry t₀ t₁ c Z₁ Z₂
      (.inl (if lam then t₁.2.1 else t₀.2.1)) fun z => IsTwoCocycle z ∧ IsBoundary z)
    (hβB : ∀ lam : Bool, fr.HasLocalEntry t₀ t₁ c Z₁ Z₂
      (.inl (if lam then t₁.2.2 else t₀.2.2)) fun z => IsTwoCocycle z ∧ IsBoundary (2 • z) ∧
        (IsBoundary z ↔ fr.endpointPairing (Z₁ (selPhi D.L (if lam then t₁.2.2 else t₀.2.2)))
          (fr.halfResidue xB) = 0)) :
    ∑ ε, cornerSign ε • phaseValue fr.d (fr.twistAt (cubeCorner t₀ t₁ ε)) (fr.k + 1) F₀
        (fr.labelledRepresentative (cubeCorner t₀ t₁ ε) 3 spec.label) =
      ∑ l : Bool, ((((fr.endpointPairing (Z₁ (selPhi D.L (if l then t₁.2.2 else t₀.2.2)))
        (fr.halfResidue xB)).val : ℚ) / 2 : ℚ) : Circle) := by
  have hG := isCubeData hS hsec hsep (by omega) hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
    hZ₁ hZ₂
  have hadm := hF.1
  let p : Bool → PrimeIdeal D.F := fun l => if l then t₁.2.2 else t₀.2.2
  let e : Bool → ZMod 2 := fun l => fr.endpointPairing (Z₁ (selPhi D.L (p l))) (fr.halfResidue xB)
  have hpne : p false ≠ p true := hneB
  have hpS : ∀ l, p l ∉ enlargedSet D := fun l => by
    cases l
    · exact not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, false)).2.2.1
    · exact not_mem_enlargedSet_of_mem_candidates (hadm (fun _ => false, false, true)).2.2.1
  have hpI : ∀ l, p l ∉ fr.inactive := fun l =>
    positionPrime_not_inactive (hadm (fun _ => false, false, l)) (.inr true)
  have entries : ∀ v : Place D.F, fr.HasLocalEntry t₀ t₁ c Z₁ Z₂ v fun z =>
      IsTwoCocycle z ∧ IsBoundary (2 • z) ∧ ((∀ l, v ≠ .inl (p l)) → IsBoundary z) ∧
        ∀ l, v = .inl (p l) → (IsBoundary z ↔ e l = 0) := by
    intro v
    by_cases hv : IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q
    · refine (entry_constant hα hS hsec hsep hk hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
        hZ₁ hZ₂ hsat v hv).mono fun z hz => ⟨hz.1, isBoundary_two_smul hz.2, fun _ => hz.2,
          fun l hl => ?_⟩
      exfalso
      subst hl
      rcases hv with h | ⟨q, hq, e'⟩
      · exact hpS l h
      · cases e'
        exact hpI l hq
    obtain ⟨q, rfl⟩ : ∃ q, v = .inl q := by
      rcases v with q | w
      · exact ⟨q, rfl⟩
      · exact (hv (Or.inl trivial)).elim
    have hqS : q ∉ enlargedSet D := fun h => hv (Or.inl h)
    have hqI : q ∉ fr.inactive := fun h => hv (Or.inr ⟨q, h, rfl⟩)
    by_cases hP : ∃ i, ∃ lam : Bool, q = if lam then t₁.1 i else t₀.1 i
    · obtain ⟨i, lam, rfl⟩ := hP
      refine (hγ i lam).mono fun z hz => ⟨hz.1, isBoundary_two_smul hz.2, fun _ => hz.2,
        fun l hl => ?_⟩
      exfalso
      have h := positionPrime_ne (hadm (fun _ => lam, false, l))
        (y := .inl i) (y' := .inr true) Sum.inl_ne_inr
      exact h (Sum.inl_injective hl)
    by_cases hA : ∃ lam : Bool, q = if lam then t₁.2.1 else t₀.2.1
    · obtain ⟨lam, rfl⟩ := hA
      refine (hβA lam).mono fun z hz => ⟨hz.1, isBoundary_two_smul hz.2, fun _ => hz.2,
        fun l hl => ?_⟩
      exfalso
      have h := positionPrime_ne (hadm (fun _ => false, lam, l))
        (y := .inr false) (y' := .inr true) (by simp)
      exact h (Sum.inl_injective hl)
    by_cases hB : ∃ lam : Bool, q = if lam then t₁.2.2 else t₀.2.2
    · obtain ⟨lam, rfl⟩ := hB
      refine (hβB lam).mono fun z hz => ⟨hz.1, hz.2.1, fun h => (h lam rfl).elim,
        fun l hl => ?_⟩
      have hl' : lam = l := by
        by_contra hne'
        have : (if lam then t₁.2.2 else t₀.2.2) = (if l then t₁.2.2 else t₀.2.2) :=
          Sum.inl_injective hl
        cases lam <;> cases l <;> simp_all
      subst hl'
      exact hz.2.2
    push Not at hP hA hB
    refine (entry_unramified hδ hS hsec hsep hk hF hne hneA hneB hlab xA xB hxA hxB f hf Z₁ Z₂
      hZ₁ hZ₂ hqS hqI (fun i => ⟨hP i false, hP i true⟩) ⟨hA false, hA true⟩
      ⟨hB false, hB true⟩).mono fun z hz => ⟨hz.1, isBoundary_two_smul hz.2, fun _ => hz.2,
        fun l hl => (hB l (Sum.inl_injective hl)).elim⟩
  choose Cl hCl hP using entries
  have hk0 : 0 < fr.k := by omega
  let q := Local.levelRefinement (Local.lowDatum_stable fr.d) hk0
  have hlev : ∀ v, Local.IsLevelStructure fr.d.lattice v
      (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
      (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) q
      (fun g => levelHom fr.d (fr.twistAt (cubeCorner t₀ t₁ (fun _ => false, false, false)))
        (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) g.1) :=
    fun v => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  exact alternating_phase hAP hRP hk hG _ hc₃ F₀ hF₀ Cl hCl p hpne
    (fun l => odd_of_not_mem_enlargedSet hS (hpS l)) e (fun v => (hP v q _ (hlev v)).1)
    (fun v => (hP v q _ (hlev v)).2.1) (fun v hv => (hP v q _ (hlev v)).2.2.1 hv)
    (fun l => (hP _ q _ (hlev _)).2.2.2 l rfl)

end CubeFrame

end B0198.Moment.Cube
