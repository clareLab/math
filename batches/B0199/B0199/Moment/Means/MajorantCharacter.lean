module

public import B0199.Moment.Means.MajorantCompositum
public import B0199.Moment.Means.BoxValue
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0198.Moment.Means (vertex flips)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem mem_fixingSubgroup_iSup {ι : Type*} (K : ι → IntermediateField D.F D.L)
    {g : Gal(D.L/D.F)} (hg : ∀ ν, g ∈ (K ν).fixingSubgroup) :
    g ∈ (⨆ ν, K ν).fixingSubgroup := by
  have h : (⨆ ν, K ν) ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    iSup_le fun ν => (IntermediateField.le_fixedField_iff_le_fixingSubgroup (H := _)
      (K := _)).mpr (Subgroup.zpowers_le.mpr (hg ν))
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup (H := _) (K := _)).mp h
    (Subgroup.mem_zpowers g)

theorem restriction_mem_inertia (K : IntermediateField D.F D.L) (Q : Ideal (𝓞 D.L))
    {g : Gal(D.L/K)} (hg : g ∈ Q.inertia Gal(D.L/K)) :
    (K.fixingSubgroupEquiv.symm g).1 ∈ Q.inertia Gal(D.L/D.F) := by
  rw [Ideal.mem_inertia] at hg ⊢
  intro x
  have e : (K.fixingSubgroupEquiv.symm g).1 • x = g • x := RingOfIntegers.ext rfl
  rw [e]
  exact hg x

def IsVertexFamily (fr : Shape D d m) (x z y : Points fr.prefixAxes) : Prop :=
  ∀ ε, ∃ P₀ P₁, prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀ ∧
    prefixPrimes fr y = some P₁ ∧ IsControlConfiguration fr P₀ P₁

def IsRow (fr : Shape D d m) (x z y : Points fr.prefixAxes) (a : fr.axisA.carrier) : Prop :=
  ∀ ε, RowCutoff fr (vertex fr.prefixAxes ε x z) y a

variable {fr : Shape D d m} {x z y : Points fr.prefixAxes}

theorem isVertexFamily_of_row {a : fr.axisA.carrier} (ha : IsRow fr x z y a) :
    IsVertexFamily fr x z y := fun ε => by
  obtain ⟨P₀, P₁, e, hx, hy, -, hc, -⟩ := ha ε
  exact ⟨P₀, P₁, hx, hy, hc⟩

theorem finiteDimensional_prefixCompositum (hV : IsVertexFamily fr x z y) :
    FiniteDimensional D.F (prefixCompositum fr x z y) := by
  have : ∀ ε : Fin fr.prefixAxes.length → Bool,
      FiniteDimensional D.F (vertexField fr (vertex fr.prefixAxes ε x z) y) := by
    intro ε
    obtain ⟨P₀, P₁, hx, hy, hc⟩ := hV ε
    rw [vertexField_eq hx hy]
    exact hc.finiteDimensional
  exact IntermediateField.finiteDimensional_iSup_of_finite

def pointPrimes (fr : Shape D d m) (x' : Points fr.prefixAxes) : Finset (PrimeIdeal D.F) :=
  by classical exact (prefixPrimes fr x').elim ∅ fun P => univ.image P

theorem mem_pointPrimes {x' : Points fr.prefixAxes} {P : Fin (m - 2) → PrimeIdeal D.F}
    (h : prefixPrimes fr x' = some P) (i : Fin (m - 2)) : P i ∈ pointPrimes fr x' := by
  classical
  unfold pointPrimes
  rw [h]
  simp

theorem card_pointPrimes_le (x' : Points fr.prefixAxes) : (pointPrimes fr x').card ≤ m - 2 := by
  classical
  unfold pointPrimes
  rcases h : prefixPrimes fr x' with _ | P
  · simp
  · simp only [Option.elim]
    exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])

open scoped Classical in
theorem vertex_prime_mem (hV : IsVertexFamily fr x z y) (ε : Fin fr.prefixAxes.length → Bool)
    {P₀ : Fin (m - 2) → PrimeIdeal D.F} (h : prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀)
    (i : Fin (m - 2)) :
    P₀ i ∈ pointPrimes fr x ∪ pointPrimes fr z ∧
      (prefixFlip fr ε i = true → P₀ i ∈ pointPrimes fr z) ∧
      (prefixFlip fr ε i = false → P₀ i ∈ pointPrimes fr x) := by
  classical
  obtain ⟨Px, -, hx, -⟩ := hV fun _ => false
  obtain ⟨Pz, -, hz, -⟩ := hV fun _ => true
  rw [vertex_false] at hx
  rw [vertex_true] at hz
  have e := prefixEntry_of_prefixPrimes h i
  rw [prefixEntry_vertex] at e
  by_cases hf : prefixFlip fr ε i = true
  · rw [ite_eq_left hf, prefixEntry_of_prefixPrimes hz i] at e
    rw [← Option.some_injective _ e]
    exact ⟨mem_union_right _ (mem_pointPrimes hz i), fun _ => mem_pointPrimes hz i,
      fun h' => absurd hf (by rw [h']; decide)⟩
  · rw [ite_eq_right hf, prefixEntry_of_prefixPrimes hx i] at e
    rw [← Option.some_injective _ e]
    exact ⟨mem_union_left _ (mem_pointPrimes hx i), fun h' => absurd h' hf,
      fun _ => mem_pointPrimes hx i⟩

open scoped Classical in
def configBase (fr : Shape D d m) (rec : GridRecord D m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    (e : PrimeIdeal D.F) : Option (PrimeIdeal D.F) :=
  if h : FiniteDimensional D.F (controlField fr P₀ P₁) then
    haveI := h
    haveI : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
    basePrime fr P₀ P₁ rec e
  else none

theorem configBase_eq {rec : GridRecord D m} {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}
    [NumberField (controlField fr P₀ P₁)] (hc : IsControlConfiguration fr P₀ P₁)
    (e : PrimeIdeal D.F) : configBase fr rec P₀ P₁ e = basePrime fr P₀ P₁ rec e := by
  unfold configBase
  rw [dite_eq_left hc.finiteDimensional]

def basePoint (fr : Shape D d m) (x' y : Points fr.prefixAxes) (a : fr.axisA.carrier) :
    Option (PrimeIdeal D.F) :=
  (prefixPrimes fr x').bind fun P₀ => (prefixPrimes fr y).bind fun P₁ =>
    (padding D m fr.H fr.recordA a).bind fun e => configBase fr fr.recordA P₀ P₁ e

theorem basePoint_eq {x' : Points fr.prefixAxes} {a : fr.axisA.carrier}
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {e : PrimeIdeal D.F}
    (hx : prefixPrimes fr x' = some P₀) (hy : prefixPrimes fr y = some P₁)
    (ha : padding D m fr.H fr.recordA a = some e) :
    basePoint fr x' y a = configBase fr fr.recordA P₀ P₁ e := by
  unfold basePoint
  simp only [hx, hy, ha, Option.bind_some]

open scoped Classical in
def rowPrimes (fr : Shape D d m) (x z y : Points fr.prefixAxes) (a : fr.axisA.carrier) :
    Finset (PrimeIdeal D.F) :=
  pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y ∪
    (padding D m fr.H fr.recordA a).toFinset ∪
    univ.biUnion fun ε => (basePoint fr (vertex fr.prefixAxes ε x z) y a).toFinset

theorem card_rowPrimes_le (a : fr.axisA.carrier) :
    (rowPrimes fr x z y a).card ≤ 3 * (m - 2) + 1 + 2 ^ (m - 2) := by
  classical
  unfold rowPrimes
  have h1 := card_pointPrimes_le (fr := fr) x
  have h2 := card_pointPrimes_le (fr := fr) z
  have h3 := card_pointPrimes_le (fr := fr) y
  have h4 : ((padding D m fr.H fr.recordA a).toFinset).card ≤ 1 := by
    rcases padding D m fr.H fr.recordA a with _ | e <;> simp
  have h5 : (univ.biUnion fun ε : Fin fr.prefixAxes.length → Bool =>
      (basePoint fr (vertex fr.prefixAxes ε x z) y a).toFinset).card ≤ 2 ^ (m - 2) := by
    refine card_biUnion_le.trans ?_
    calc ∑ ε : Fin fr.prefixAxes.length → Bool,
          ((basePoint fr (vertex fr.prefixAxes ε x z) y a).toFinset).card
        ≤ ∑ _ε : Fin fr.prefixAxes.length → Bool, 1 := by
          refine sum_le_sum fun ε _ => ?_
          rcases basePoint fr (vertex fr.prefixAxes ε x z) y a with _ | e <;> simp
      _ = 2 ^ (m - 2) := by
          rw [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, length_prefixAxes]
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (card_union_le _ _) _) _) _).trans ?_
  omega

theorem rowPrimes_facts {a : fr.axisA.carrier} (ha : IsRow fr x z y a)
    (ε : Fin fr.prefixAxes.length → Bool) {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}
    {e : PrimeIdeal D.F} (hx : prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀)
    (hy : prefixPrimes fr y = some P₁) (hae : padding D m fr.H fr.recordA a = some e)
    {e₀ : PrimeIdeal D.F} (hanc : basePoint fr (vertex fr.prefixAxes ε x z) y a = some e₀) :
    (∀ i, P₀ i ∈ rowPrimes fr x z y a ∧ P₁ i ∈ rowPrimes fr x z y a) ∧
      e ∈ rowPrimes fr x z y a ∧ e₀ ∈ rowPrimes fr x z y a := by
  classical
  have hV := isVertexFamily_of_row ha
  unfold rowPrimes
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rcases mem_union.mp (vertex_prime_mem hV ε hx i).1 with h | h
    · simp [h]
    · simp [h]
  · simp [mem_pointPrimes hy i]
  · simp [hae]
  · refine mem_union_right _ (mem_biUnion.mpr ⟨ε, mem_univ _, ?_⟩)
    rw [hanc]
    simp

open scoped Classical in
def rowCharacter (hlat : Main.LowLatticesSpec) (fr : Shape D d m) (spec : fr.Specification)
    (w : ZMod D.p) (x z y : Points fr.prefixAxes) (a : fr.axisA.carrier) :
    Gal(D.L/prefixCompositum fr x z y) →* Multiplicative (ZMod D.p) :=
  if ha : IsRow fr x z y a then
    MonoidHom.mk' (fun σ => Multiplicative.ofAdd (rowPhase fr spec w x z y a
      ((prefixCompositum fr x z y).fixingSubgroupEquiv.symm σ).1)) fun σ τ => by
      rw [map_mul, Subgroup.coe_mul, rowPhase_add hlat fr spec w ha
        ((prefixCompositum fr x z y).fixingSubgroupEquiv.symm σ).2, ofAdd_add]
  else 1

theorem rowCharacter_apply (hlat : Main.LowLatticesSpec) (spec : fr.Specification) (w : ZMod D.p)
    {a : fr.axisA.carrier} (ha : IsRow fr x z y a) (g : Gal(D.L/D.F))
    (hg : g ∈ (prefixCompositum fr x z y).fixingSubgroup) :
    rowCharacter hlat fr spec w x z y a ((prefixCompositum fr x z y).fixingSubgroupEquiv ⟨g, hg⟩) =
      Multiplicative.ofAdd (rowPhase fr spec w x z y a g) := by
  unfold rowCharacter
  rw [dite_eq_left ha, MonoidHom.mk'_apply, MulEquiv.symm_apply_apply]

theorem isLocallyConstant_rowPhase (spec : fr.Specification) (w : ZMod D.p)
    {a : fr.axisA.carrier} (ha : IsRow fr x z y a) :
    IsLocallyConstant (rowPhase fr spec w x z y a) := by
  unfold rowPhase
  refine isLocallyConstant_finset_sum _ _ fun ε _ => ?_
  obtain ⟨P₀, P₁, e, hx, hy, hae, hc, -⟩ := ha ε
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  have := hc.finite
  let := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  simp only [endpointControl_eq hx hy hae]
  exact (controlAt_isLocallyConstant hc e).comp fun X =>
    ((-1 : ℤ) ^ flips ε) • (w * xiForm D d.lattice (m - 2) X (fr.cubeZB spec))

theorem isLocallyConstant_rowCharacter (hlat : Main.LowLatticesSpec) (spec : fr.Specification)
    (w : ZMod D.p) {a : fr.axisA.carrier} (ha : IsRow fr x z y a) :
    IsLocallyConstant (rowCharacter hlat fr spec w x z y a) := by
  have := finiteDimensional_prefixCompositum (isVertexFamily_of_row ha)
  have h := (isLocallyConstant_rowPhase spec w ha).comp_continuous
    (continuous_subtype_val.comp
      (B0198.RamifiedCharacters.continuous_restriction (prefixCompositum fr x z y)))
  have e : ⇑(rowCharacter hlat fr spec w x z y a) = Multiplicative.ofAdd ∘
      (rowPhase fr spec w x z y a ∘
        (Subtype.val ∘ ⇑(prefixCompositum fr x z y).fixingSubgroupEquiv.symm)) := by
    funext σ
    unfold rowCharacter
    rw [dite_eq_left ha]
    rfl
  rw [e]
  exact h.comp _

theorem xiForm_zero_left (hadd : ResidueFormAdditive) (Y : Xi D d.lattice (m - 2)) :
    xiForm D d.lattice (m - 2) 0 Y = 0 := by
  have h := xiForm_add_left (d := d) hadd 0 0 Y
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem rowPhase_eq_zero (hlat : Main.LowLatticesSpec) (spec : fr.Specification) (w : ZMod D.p)
    {a : fr.axisA.carrier} (ha : IsRow fr x z y a) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (hqR : q ∉ rowPrimes fr x z y a)
    (P : Ideal (𝓞 D.L)) [P.IsPrime] [P.LiesOver q.asIdeal] {g : Gal(D.L/D.F)}
    (hgI : g ∈ P.inertia Gal(D.L/D.F)) (hgT : g ∈ (prefixCompositum fr x z y).fixingSubgroup) :
    rowPhase fr spec w x z y a g = 0 := by
  have hadd := residueFormAdditive_holds hlat
  unfold rowPhase
  refine Finset.sum_eq_zero fun ε _ => ?_
  obtain ⟨P₀, P₁, e, hx, hy, hae, hc, he⟩ := ha ε
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  have := hc.finite
  let := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  obtain ⟨e₀, he₀⟩ := basePrime_isSome hae he
  have hpa : basePoint fr (vertex fr.prefixAxes ε x z) y a = some e₀ := by
    rw [basePoint_eq hx hy hae, configBase_eq hc]
    exact he₀
  obtain ⟨hP, hE, hE₀⟩ := rowPrimes_facts ha ε hx hy hae hpa
  have hK := fixing_prefixCompositum_le ε hx hy hgT
  rw [endpointControl_eq hx hy hae,
    controlAt_inertia_conj hc he₀ hq hpq (fun i => ⟨fun h => hqR (h ▸ (hP i).1),
      fun h => hqR (h ▸ (hP i).2)⟩) (fun h => hqR (h ▸ hE)) (fun h => hqR (h ▸ hE₀)) P hgI hK,
    xiForm_zero_left hadd, mul_zero, smul_zero]

theorem rowPhase_conj (htame : Local.TameGeneratorP) (hbig : Arith.EnlargedSetSpec)
    (hunif : Main.UniformiserSpec) (spec : fr.Specification) (w : ZMod D.p)
    {a : fr.axisA.carrier} (ha : IsRow fr x z y a) {e : PrimeIdeal D.F}
    (hae : padding D m fr.H fr.recordA a = some e)
    (hnot : ∀ ε, basePoint fr (vertex fr.prefixAxes ε x z) y a ≠ some e)
    (act : (Fin fr.prefixAxes.length → Bool) → Gal(D.L/D.F) → Xi D d.lattice (m - 2) →
      Xi D d.lattice (m - 2))
    (hact : ∀ ε P₀ P₁, prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀ →
      prefixPrimes fr y = some P₁ → act ε = prefixXiAct fr P₀ P₁)
    (σ : Gal(D.L/D.F)) :
    rowPhase fr spec w x z y a (σ * selTau D e * σ⁻¹) =
      ∑ ε, ((-1 : ℤ) ^ flips ε) • (w * xiForm D d.lattice (m - 2)
        (act ε σ (endpointVector fr spec (posA m))) (fr.cubeZB spec)) := by
  unfold rowPhase
  refine Finset.sum_congr rfl fun ε _ => ?_
  obtain ⟨P₀, P₁, e', hx, hy, hae', hc, he⟩ := ha ε
  have hee : e' = e := Option.some_injective _ (hae'.symm.trans hae)
  subst hee
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  have := hc.finite
  let := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  have hN := controlField_normal hc
  obtain ⟨e₀, he₀⟩ := basePrime_isSome hae' he
  have hne : e₀ ≠ e' := by
    intro h
    apply hnot ε
    rw [basePoint_eq hx hy hae', configBase_eq hc, he₀, h]
  have hpe : (D.p : 𝓞 D.F) ∉ e'.asIdeal := fun h => he.1 ((hbig D).2.1 e' h)
  have hτ : selTau D e' ∈ (controlField fr P₀ P₁).fixingSubgroup :=
    mem_fixing_of_split he (htame D e' hpe).1.1
  have hconj : σ * selTau D e' * σ⁻¹ ∈ (controlField fr P₀ P₁).fixingSubgroup :=
    hN.conj_mem _ hτ σ
  rw [endpointControl_eq hx hy hae', hact ε P₀ P₁ hx hy,
    cocycle_conj_eq hc.distrib (controlAt_cocycle hc hc.primitive e') (hc.trivial _ hconj),
    controlAt_tame_single htame hbig hunif hc he he₀ hne]

end B0199.Moment.Means
