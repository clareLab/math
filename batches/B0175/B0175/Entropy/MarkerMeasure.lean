module

public import B0175.Entropy.MarkerSystem
public import B0175.Entropy.HaarUniqueness
public import B0175.Entropy.Patterns

@[expose] public section

namespace B0175

open MeasureTheory Topology

section Phase

variable {p : ℕ} [Fact p.Prime]

noncomputable instance measurableSpacePadicInt : MeasurableSpace (PadicInt p) := borel _

instance borelSpacePadicInt : BorelSpace (PadicInt p) := ⟨rfl⟩

theorem markerDigit_zero : markerDigit p 0 = 1 := by
  unfold markerDigit
  rw [dite_eq_right]
  push Not
  exact fun J => phaseResidue_zero J

theorem measurableSet_setOf_markerDigit_eq (v : ℕ) :
    MeasurableSet {z : PadicInt p | markerDigit p z = v} := by
  have e : {z : PadicInt p | markerDigit p z = v} =
      {z | z = 0 ∧ v = 1} ∪ ⋃ J, phaseResidue p J ⁻¹' {r | r ≠ 0 ∧ firstDigit (p ^ 2) r = v} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro hz
      by_cases h0 : z = 0
      · subst h0
        exact Or.inl ⟨rfl, by rw [← hz, markerDigit_zero]⟩
      · right
        by_contra hc
        push Not at hc
        apply h0
        refine eq_zero_of_forall_phaseResidue fun J => ?_
        by_contra hJ
        exact hc J hJ (by rw [← markerDigit_eq hJ, hz])
    · rintro (⟨rfl, rfl⟩ | ⟨J, hJ, hv⟩)
      · exact markerDigit_zero
      · rw [markerDigit_eq hJ, hv]
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun J =>
    (continuous_phaseResidue J).measurable (MeasurableSet.of_discrete))
  by_cases hv : v = 1
  · simp only [hv, and_true]
    exact MeasurableSet.singleton 0
  · simp only [hv, and_false, Set.ofPred_false]
    exact MeasurableSet.empty

theorem measurable_markerDigit : Measurable (markerDigit p) :=
  measurable_to_countable' fun v => measurableSet_setOf_markerDigit_eq v

theorem measurableSet_setOf_inMarkerClass (κ : MarkerClass p) :
    MeasurableSet {z : PadicInt p | InMarkerClass κ z} :=
  (isClopen_setOf_inMarkerClass κ).isOpen.measurableSet

open Classical in
noncomputable def classValue {A : Type*} [Zero A] (z : PadicInt p) (v : MarkerClass p → A) : A :=
  if h : ∃ κ, InMarkerClass κ z then v h.choose else 0

theorem classValue_of_mem {A : Type*} [Zero A] {z : PadicInt p} {κ : MarkerClass p}
    (hκ : InMarkerClass κ z) (v : MarkerClass p → A) : classValue z v = v κ := by
  have h : ∃ κ, InMarkerClass κ z := ⟨κ, hκ⟩
  unfold classValue
  rw [dite_eq_left h, inMarkerClass_unique h.choose_spec hκ]

theorem classValue_of_not {A : Type*} [Zero A] {z : PadicInt p}
    (h : ¬∃ κ, InMarkerClass κ z) (v : MarkerClass p → A) : classValue z v = 0 := by
  unfold classValue
  rw [dite_eq_right h]

theorem measurable_classValue {Ω A : Type*} [MeasurableSpace Ω] [Zero A] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] {f : Ω → PadicInt p} (hf : Measurable f)
    {v : Ω → MarkerClass p → A} (hv : ∀ κ, Measurable fun ω => v ω κ) :
    Measurable fun ω => classValue (f ω) (v ω) := by
  refine measurable_to_countable' fun a => ?_
  have e : (fun ω => classValue (f ω) (v ω)) ⁻¹' {a} =
      (⋃ κ, (f ⁻¹' {z | InMarkerClass κ z}) ∩ ((fun ω => v ω κ) ⁻¹' {a})) ∪
        ((⋃ κ, f ⁻¹' {z | InMarkerClass κ z})ᶜ ∩ {_ω | (0 : A) = a}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases h : ∃ κ, InMarkerClass κ (f ω)
    · obtain ⟨κ, hκ⟩ := h
      rw [classValue_of_mem hκ]
      constructor
      · intro ha
        exact Or.inl ⟨κ, hκ, ha⟩
      · rintro (⟨κ', hκ', ha⟩ | ⟨hn, -⟩)
        · rw [inMarkerClass_unique hκ hκ']
          exact ha
        · exact (hn ⟨κ, hκ⟩).elim
    · rw [classValue_of_not h]
      constructor
      · intro ha
        exact Or.inr ⟨h, ha⟩
      · rintro (⟨κ', hκ', -⟩ | ⟨-, ha⟩)
        · exact (h ⟨κ', hκ'⟩).elim
        · exact ha
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun κ =>
    (hf (measurableSet_setOf_inMarkerClass κ)).inter ((hv κ) (MeasurableSet.singleton a)))
    ((MeasurableSet.iUnion fun κ => hf (measurableSet_setOf_inMarkerClass κ)).compl.inter ?_)
  by_cases ha : (0 : A) = a
  · simp only [ha, Set.ofPred_true, MeasurableSet.univ]
  · simp only [ha, Set.ofPred_false, MeasurableSet.empty]

end Phase

section Measure

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ A : Type*} [AddCommGroup A]
  (L : Λ → MarkerClass p → Subgroup Γ) (Y : ∀ i κ, AddSubgroup (L i κ → A))

def coinducedAddSubgroup {L : Subgroup Γ} (Y : AddSubgroup (L → A)) : AddSubgroup (Γ → A) where
  carrier := {y | ∀ g, (fun l : L => y (g * l)) ∈ Y}
  add_mem' hy hy' g := add_mem (hy g) (hy' g)
  zero_mem' _ := zero_mem Y
  neg_mem' hy g := neg_mem (hy g)

theorem shift_mem_coinducedAddSubgroup {L : Subgroup Γ} {Y : AddSubgroup (L → A)} {y : Γ → A}
    (hy : y ∈ coinducedAddSubgroup Y) (g : Γ) :
    (fun h => y (g * h)) ∈ coinducedAddSubgroup Y := by
  intro g'
  have := hy (g * g')
  simpa only [mul_assoc] using this

noncomputable def basePhase (g : Γ) : PadicInt p := phaseOf ψ (cosetOffset M g)

theorem isPhaseFunction_basePhase : IsPhaseFunction (p := p) ψ (basePhase ψ) := by
  intro g m
  simp only [basePhase, cosetOffset_mul, phaseOf_mul]

abbrev MarkerParameters (p : ℕ) [Fact p.Prime] (Γ Λ A : Type*) : Type _ :=
  (Γ → PadicInt p) × (Λ → MarkerClass p → Γ → A)

variable (M) in
def markerParameterSubgroup : AddSubgroup (MarkerParameters p Γ Λ A) where
  carrier := {q | (∀ (g : Γ) (m : M), q.1 (g * m) = q.1 g) ∧
    ∀ i κ, q.2 i κ ∈ coinducedAddSubgroup (Y i κ)}
  add_mem' hq hq' := ⟨fun g m => by
      simp only [Prod.fst_add, Pi.add_apply, hq.1 g m, hq'.1 g m],
    fun i κ => add_mem (hq.2 i κ) (hq'.2 i κ)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => zero_mem _⟩
  neg_mem' hq := ⟨fun g m => by simp only [Prod.fst_neg, Pi.neg_apply, hq.1 g m],
    fun i κ => neg_mem (hq.2 i κ)⟩

noncomputable def markerMap (q : MarkerParameters p Γ Λ A) : Γ → Fin (p ^ 2) × (Λ → A) :=
  fun h => (⟨markerDigit p (q.1 h + basePhase ψ h), markerDigit_lt _⟩,
    fun i => classValue (q.1 h + basePhase ψ h) fun κ => q.2 i κ h)

theorem markerMap_mem (hL : ∀ i κ, L i κ ≤ M)
    (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1) {q : MarkerParameters p Γ Λ A}
    (hq : q ∈ markerParameterSubgroup M L Y) : markerMap ψ q ∈ markerSystem ψ L Y := by
  have hz : IsPhaseFunction ψ (fun h => q.1 h + basePhase ψ h) := by
    intro g m
    show q.1 (g * m) + basePhase ψ (g * m) = q.1 g + basePhase ψ g + phaseOf ψ m
    rw [hq.1 g m, isPhaseFunction_basePhase ψ g m, add_assoc]
  have hz1 : ∀ (h : Γ) (m : M), ψ m = 1 →
      q.1 (h * m) + basePhase ψ (h * m) = q.1 h + basePhase ψ h := by
    intro h m hm
    have := hz h m
    simp only [phaseOf_of_eq_one ψ hm, add_zero] at this
    exact this
  refine ⟨_, hz, fun h m hm => ?_, fun h _ => rfl, fun h i κ hκ => ?_⟩
  · exact Fin.ext (by simp only [markerMap, hz1 h m hm])
  · have e : (fun l : L i κ => (markerMap ψ q (h * l)).2 i) = fun l : L i κ => q.2 i κ (h * l) := by
      funext l
      have hl : (l : Γ) ∈ M := hL i κ l.2
      have e1 := hz1 h ⟨l, hl⟩ (hψ i κ ⟨l, hl⟩ l.2)
      simp only [markerMap]
      rw [e1, classValue_of_mem hκ]
    rw [e]
    exact hq.2 i κ h

noncomputable def phaseCorrection (g : Γ) : Γ → PadicInt p :=
  fun h => basePhase ψ (g⁻¹ * h) - basePhase ψ h

noncomputable def parameterShift (g : Γ) :
    MarkerParameters p Γ Λ A ≃+ MarkerParameters p Γ Λ A where
  toFun q := (fun h => q.1 (g⁻¹ * h), fun i κ h => q.2 i κ (g⁻¹ * h))
  invFun q := (fun h => q.1 (g * h), fun i κ h => q.2 i κ (g * h))
  left_inv q := by
    ext
    · simp
    · simp
  right_inv q := by
    ext
    · simp
    · simp
  map_add' _ _ := rfl

theorem markerMap_shift (g : Γ) (q : MarkerParameters p Γ Λ A) :
    (fun h => markerMap ψ q (g⁻¹ * h)) =
      markerMap ψ (parameterShift g q + ((phaseCorrection ψ g, 0) : MarkerParameters p Γ Λ A)) := by
  funext h
  have e : q.1 (g⁻¹ * h) + basePhase ψ (g⁻¹ * h) =
      q.1 (g⁻¹ * h) + phaseCorrection ψ g h + basePhase ψ h := by
    simp only [phaseCorrection]
    ring
  simp only [markerMap, parameterShift, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero, e]

theorem phaseCorrection_mem (g : Γ) :
    ((phaseCorrection ψ g, 0) : MarkerParameters p Γ Λ A) ∈ markerParameterSubgroup M L Y := by
  refine ⟨fun h m => ?_, fun i κ => zero_mem _⟩
  show basePhase ψ (g⁻¹ * (h * m)) - basePhase ψ (h * m) =
    basePhase ψ (g⁻¹ * h) - basePhase ψ h
  rw [← mul_assoc, isPhaseFunction_basePhase ψ _ m, isPhaseFunction_basePhase ψ h m]
  ring

theorem parameterShift_mem_iff (g : Γ) (q : MarkerParameters p Γ Λ A) :
    parameterShift g q ∈ markerParameterSubgroup M L Y ↔ q ∈ markerParameterSubgroup M L Y := by
  constructor
  · intro hq
    refine ⟨fun h m => ?_, fun i κ => ?_⟩
    · have := hq.1 (g * h) m
      simpa [parameterShift, mul_assoc] using this
    · have := shift_mem_coinducedAddSubgroup (hq.2 i κ) g
      simpa [parameterShift] using this
  · intro hq
    refine ⟨fun h m => ?_, fun i κ => shift_mem_coinducedAddSubgroup (hq.2 i κ) g⁻¹⟩
    have := hq.1 (g⁻¹ * h) m
    simpa [parameterShift, mul_assoc] using this

variable [TopologicalSpace A]

theorem isClosed_markerParameterSubgroup (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    IsClosed (markerParameterSubgroup M L Y : Set (MarkerParameters p Γ Λ A)) := by
  have e : (markerParameterSubgroup M L Y : Set (MarkerParameters p Γ Λ A)) =
      (⋂ g, ⋂ m : M, {q : MarkerParameters p Γ Λ A | q.1 (g * m) = q.1 g}) ∩
      ⋂ i, ⋂ κ, ⋂ g, (fun q : MarkerParameters p Γ Λ A => fun l : L i κ => q.2 i κ (g * l)) ⁻¹'
        (Y i κ : Set (L i κ → A)) := by
    ext q
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq]
    rfl
  rw [e]
  refine (isClosed_iInter fun g => isClosed_iInter fun m => ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun κ => isClosed_iInter fun g => ?_)
  · exact isClosed_eq ((continuous_apply _).comp continuous_fst)
      ((continuous_apply _).comp continuous_fst)
  · exact (hY i κ).preimage (continuous_pi fun l =>
      (continuous_apply _).comp ((continuous_apply κ).comp
        ((continuous_apply i).comp continuous_snd)))

omit [TopologicalSpace A] in
theorem measurable_markerMap [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] :
    Measurable (markerMap (p := p) (Λ := Λ) (A := A) ψ) := by
  refine Measurable.of_eval fun h => Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
  · have hz : Measurable fun q : MarkerParameters p Γ Λ A => q.1 h + basePhase ψ h :=
      ((measurable_pi_apply h).comp measurable_fst).add_const _
    refine measurable_to_countable' fun v => ?_
    have e : (fun q : MarkerParameters p Γ Λ A =>
        (⟨markerDigit p (q.1 h + basePhase ψ h), markerDigit_lt _⟩ : Fin (p ^ 2))) ⁻¹' {v} =
        (fun q : MarkerParameters p Γ Λ A => q.1 h + basePhase ψ h) ⁻¹'
          {z | markerDigit p z = v} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff]
    rw [e]
    exact hz (measurableSet_setOf_markerDigit_eq _)
  · exact measurable_classValue (((measurable_pi_apply h).comp measurable_fst).add_const _)
      fun κ => (measurable_pi_apply h).comp ((measurable_pi_apply κ).comp
        ((measurable_pi_apply i).comp measurable_snd))

end Measure

section Haar

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ A : Type*} [AddCommGroup A]
  (L : Λ → MarkerClass p → Subgroup Γ) (Y : ∀ i κ, AddSubgroup (L i κ → A))
  [TopologicalSpace A] [DiscreteTopology A] [Finite A] [MeasurableSpace A] [BorelSpace A]
  [IsTopologicalAddGroup A] [Countable Γ] [Countable Λ]

instance borelSpace_phaseFunctions : BorelSpace (Γ → PadicInt p) := Pi.borelSpace

instance borelSpace_markerValues : BorelSpace (Λ → MarkerClass p → Γ → A) := Pi.borelSpace

instance secondCountableTopology_markerParameters :
    SecondCountableTopology (MarkerParameters p Γ Λ A) := inferInstance

instance borelSpace_markerParameters : BorelSpace (MarkerParameters p Γ Λ A) := Prod.borelSpace

instance measurableAdd₂_markerParameters : MeasurableAdd₂ (MarkerParameters p Γ Λ A) :=
  ⟨continuous_add.measurable⟩

theorem exists_markerParameterHaar (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    ∃ μ : Measure (MarkerParameters p Γ Λ A), IsProbabilityMeasure μ ∧
      μ (markerParameterSubgroup M L Y) = 1 ∧
        ∀ y ∈ markerParameterSubgroup M L Y, μ.map (· + y) = μ :=
  exists_haarMeasure _ (isClosed_markerParameterSubgroup L Y hY)

variable (M) in
noncomputable def markerParameterHaar (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    Measure (MarkerParameters p Γ Λ A) :=
  (exists_markerParameterHaar (M := M) L Y hY).choose

noncomputable def markerMeasure (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    Measure (Γ → Fin (p ^ 2) × (Λ → A)) :=
  (markerParameterHaar M L Y hY).map (markerMap ψ)

omit [DiscreteTopology A] [Finite A] [MeasurableSpace A] [BorelSpace A]
  [IsTopologicalAddGroup A] [Countable Γ] [Countable Λ] in
theorem continuous_parameterShift (g : Γ) :
    Continuous (parameterShift (p := p) (Λ := Λ) (A := A) g) :=
  (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
    (continuous_pi fun i => continuous_pi fun κ => continuous_pi fun _ =>
    (continuous_apply _).comp ((continuous_apply κ).comp ((continuous_apply i).comp
      continuous_snd)))

theorem markerMeasure_spec [MeasurableSingletonClass A] (hL : ∀ i κ, L i κ ≤ M)
    (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
    (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    IsProbabilityMeasure (markerMeasure ψ L Y hY) ∧
      markerMeasure ψ L Y hY (markerSystem ψ L Y) = 1 ∧
        ∀ g : Γ, (markerMeasure ψ L Y hY).map (fun x h => x (g⁻¹ * h)) =
          markerMeasure ψ L Y hY := by
  obtain ⟨hμ, hG, hinv⟩ := (exists_markerParameterHaar (M := M) L Y hY).choose_spec
  have hμH : markerParameterHaar M L Y hY = (exists_markerParameterHaar (M := M) L Y hY).choose :=
    rfl
  rw [← hμH] at hμ hG hinv
  have hm := measurable_markerMap (p := p) (Λ := Λ) (A := A) ψ
  have hGm : MeasurableSet (markerParameterSubgroup M L Y : Set (MarkerParameters p Γ Λ A)) :=
    (isClosed_markerParameterSubgroup L Y hY).measurableSet
  have hprob : IsProbabilityMeasure (markerMeasure ψ L Y hY) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hμ
  refine ⟨hprob, le_antisymm prob_le_one ?_, fun g => ?_⟩
  · rw [← hG]
    refine (measure_mono fun q hq => ?_).trans (Measure.le_map_apply hm.aemeasurable _)
    exact markerMap_mem ψ L Y hL hψ hq
  · have hs : Measurable fun x : Γ → Fin (p ^ 2) × (Λ → A) => fun h => x (g⁻¹ * h) :=
      Measurable.of_eval fun h => measurable_pi_apply _
    have hA : Measurable (parameterShift (p := p) (Λ := Λ) (A := A) g) :=
      (continuous_parameterShift g).measurable
    have hc := phaseCorrection_mem ψ L Y g
    have hT : (fun x : Γ → Fin (p ^ 2) × (Λ → A) => fun h => x (g⁻¹ * h)) ∘ markerMap ψ =
        markerMap ψ ∘ (· + ((phaseCorrection ψ g, 0) : MarkerParameters p Γ Λ A)) ∘
          parameterShift g := by
      funext q
      exact markerMap_shift ψ g q
    unfold markerMeasure
    rw [Measure.map_map hs hm, hT, ← Measure.map_map hm
      ((measurable_add_const _).comp hA), ← Measure.map_map (measurable_add_const _) hA,
      map_addEquiv_eq hGm hG hinv _ hA (parameterShift_mem_iff L Y g), hinv _ hc]

end Haar

end B0175
