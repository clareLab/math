module

public import B0182.Coupling.ConditionalExpectation

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace

section Generators

variable {α : Type*}

theorem isPiSystem_inter_measurableSets (m₁ m₂ : MeasurableSpace α) :
    IsPiSystem {u : Set α | ∃ b c, MeasurableSet[m₁] b ∧ MeasurableSet[m₂] c ∧ u = b ∩ c} := by
  rintro _ ⟨b, c, hb, hc, rfl⟩ _ ⟨b', c', hb', hc', rfl⟩ _
  refine ⟨b ∩ b', c ∩ c', hb.inter hb', hc.inter hc', ?_⟩
  ext x
  simp only [Set.mem_inter_iff]
  tauto

theorem generateFrom_inter_measurableSets (m₁ m₂ : MeasurableSpace α) :
    generateFrom {u : Set α | ∃ b c, MeasurableSet[m₁] b ∧ MeasurableSet[m₂] c ∧ u = b ∩ c} =
      m₁ ⊔ m₂ := by
  refine le_antisymm (generateFrom_le ?_) (sup_le ?_ ?_)
  · rintro _ ⟨b, c, hb, hc, rfl⟩
    exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) b hb).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) c hc)
  · intro b hb
    exact measurableSet_generateFrom ⟨b, Set.univ, hb, MeasurableSet.univ, (Set.inter_univ b).symm⟩
  · intro c hc
    exact measurableSet_generateFrom
      ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩

theorem indicator_inter_one_eq_mul (s t : Set α) :
    (s ∩ t).indicator (fun _ => (1 : ℝ)) =
      s.indicator (fun _ => (1 : ℝ)) * t.indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]

end Generators

section Coordinates

variable {S Ω : Type*} [mΩ : MeasurableSpace Ω]

@[instance_reducible]
def coordinateSigma (T : Set S) : MeasurableSpace (S → Ω) :=
  ⨆ v ∈ T, MeasurableSpace.comap (fun x : S → Ω => x v) mΩ

theorem coordinateSigma_mono {T T' : Set S} (h : T ⊆ T') :
    coordinateSigma (Ω := Ω) T ≤ coordinateSigma T' :=
  biSup_mono fun _ hv => h hv

theorem coordinateSigma_le (T : Set S) : coordinateSigma (Ω := Ω) T ≤ MeasurableSpace.pi :=
  iSup₂_le fun v _ => (measurable_pi_apply v).comap_le

theorem coordinateSigma_union (T T' : Set S) :
    coordinateSigma (Ω := Ω) (T ∪ T') = coordinateSigma T ⊔ coordinateSigma T' :=
  iSup_union

theorem measurable_coordinateSigma_apply {T : Set S} {v : S} (hv : v ∈ T) :
    Measurable[coordinateSigma T] fun x : S → Ω => x v :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun v (_ : v ∈ T) =>
    MeasurableSpace.comap (fun x : S → Ω => x v) mΩ) v hv)

theorem integrable_indicator_one {μ : Measure (S → Ω)} [IsFiniteMeasure μ] {T : Set S}
    {b : Set (S → Ω)} (hb : MeasurableSet[coordinateSigma T] b) :
    Integrable (b.indicator fun _ => (1 : ℝ)) μ :=
  (integrable_const 1).indicator (coordinateSigma_le T b hb)

theorem stronglyMeasurable_indicator_one {T : Set S} {b : Set (S → Ω)}
    (hb : MeasurableSet[coordinateSigma T] b) :
    StronglyMeasurable[coordinateSigma T] (b.indicator fun _ => (1 : ℝ)) :=
  stronglyMeasurable_const.indicator hb

variable [Countable S] [StandardBorelSpace Ω] (μ : Measure (S → Ω)) [IsFiniteMeasure μ]

def CondIndepIndexSets (T₁ T₂ : Set S) : Prop :=
  CondIndep (coordinateSigma (T₁ ∩ T₂)) (coordinateSigma T₁) (coordinateSigma T₂)
    (coordinateSigma_le _) μ

variable {μ}

theorem CondIndepIndexSets.symm {T₁ T₂ : Set S} (h : CondIndepIndexSets μ T₁ T₂) :
    CondIndepIndexSets μ T₂ T₁ :=
  condIndep_congr (by rw [Set.inter_comm]) _ _ (CondIndep.symm h)

theorem condExp_ae_eq_of_condIndepIndexSets {T₁ T₂ : Set S} (h : CondIndepIndexSets μ T₁ T₂)
    {f : (S → Ω) → ℝ} (hf : StronglyMeasurable[coordinateSigma T₁] f) (hfi : Integrable f μ) :
    μ[f | coordinateSigma T₂] =ᵐ[μ] μ[f | coordinateSigma (T₁ ∩ T₂)] :=
  condExp_ae_eq_of_condIndep (coordinateSigma_le _) (coordinateSigma_le _) (coordinateSigma_le _)
    (coordinateSigma_mono Set.inter_subset_right) h hf hfi

theorem condExp_ae_eq_of_condIndepIndexSets' {T₁ T₂ : Set S} (h : CondIndepIndexSets μ T₁ T₂)
    {f : (S → Ω) → ℝ} (hf : StronglyMeasurable[coordinateSigma T₂] f) (hfi : Integrable f μ) :
    μ[f | coordinateSigma T₁] =ᵐ[μ] μ[f | coordinateSigma (T₁ ∩ T₂)] :=
  condExp_ae_eq_of_condIndep (coordinateSigma_le _) (coordinateSigma_le _) (coordinateSigma_le _)
    (coordinateSigma_mono Set.inter_subset_left) (CondIndep.symm h) hf hfi

theorem condIndepIndexSets_of_aestronglyMeasurable {T₁ T₂ : Set S} {p : Set (Set (S → Ω))}
    (hp : IsPiSystem p) (hpm : coordinateSigma T₂ = generateFrom p)
    (hpmeas : ∀ t ∈ p, MeasurableSet[coordinateSigma T₂] t)
    (h : ∀ t ∈ p, AEStronglyMeasurable[coordinateSigma (T₁ ∩ T₂)]
      (μ⟦t | coordinateSigma T₁⟧) μ) :
    CondIndepIndexSets μ T₁ T₂ :=
  condIndep_of_condExp_ae_eq (coordinateSigma_le _) (coordinateSigma_le _) (coordinateSigma_le _)
    (coordinateSigma_mono Set.inter_subset_left) hp hpm hpmeas fun t ht =>
      condExp_ae_eq_of_aestronglyMeasurable (coordinateSigma_le _)
        (coordinateSigma_mono Set.inter_subset_left) (h t ht)

theorem condIndepIndexSets_of_forall {T₁ T₂ : Set S}
    (h : ∀ t, MeasurableSet[coordinateSigma T₂] t →
      AEStronglyMeasurable[coordinateSigma (T₁ ∩ T₂)] (μ⟦t | coordinateSigma T₁⟧) μ) :
    CondIndepIndexSets μ T₁ T₂ :=
  condIndepIndexSets_of_aestronglyMeasurable (@isPiSystem_measurableSet _ (coordinateSigma T₂))
    (@generateFrom_measurableSet _ (coordinateSigma T₂)).symm (fun _ ht => ht) h

theorem condIndepIndexSets_of_subset {F T : Set S} (h : F ⊆ T) : CondIndepIndexSets μ F T :=
  condIndepIndexSets_of_forall fun t _ => by
    rw [Set.inter_eq_left.2 h]
    exact stronglyMeasurable_condExp.aestronglyMeasurable

theorem condIndepIndexSets_of_superset {F T : Set S} (h : F ⊆ T) : CondIndepIndexSets μ T F :=
  (condIndepIndexSets_of_subset h).symm

theorem condIndepIndexSets_of_union {T₁ T₂ T₃ : Set S}
    (h : ∀ b c, MeasurableSet[coordinateSigma T₂] b → MeasurableSet[coordinateSigma T₃] c →
      AEStronglyMeasurable[coordinateSigma (T₁ ∩ (T₂ ∪ T₃))]
        (μ[b.indicator (fun _ => (1 : ℝ)) * c.indicator (fun _ => (1 : ℝ)) |
          coordinateSigma T₁]) μ) :
    CondIndepIndexSets μ T₁ (T₂ ∪ T₃) := by
  refine condIndepIndexSets_of_aestronglyMeasurable
    (isPiSystem_inter_measurableSets (coordinateSigma T₂) (coordinateSigma T₃)) ?_ ?_ ?_
  · rw [coordinateSigma_union, generateFrom_inter_measurableSets]
  · rintro _ ⟨b, c, hb, hc, rfl⟩
    rw [coordinateSigma_union]
    exact ((le_sup_left : coordinateSigma T₂ ≤ coordinateSigma T₂ ⊔ coordinateSigma T₃) b
      hb).inter ((le_sup_right : coordinateSigma T₃ ≤ coordinateSigma T₂ ⊔ coordinateSigma T₃)
        c hc)
  · rintro _ ⟨b, c, hb, hc, rfl⟩
    rw [indicator_inter_one_eq_mul]
    exact h b c hb hc

theorem condIndepIndexSets_three {A B C : Set S} (hAB : CondIndepIndexSets μ A B)
    (h1 : CondIndepIndexSets μ (A ∩ B) C) (h2 : CondIndepIndexSets μ (A ∪ B) C)
    (hBC : B ∩ C ⊆ A) :
    CondIndepIndexSets μ B C ∧ CondIndepIndexSets μ A (B ∪ C) ∧
      CondIndepIndexSets μ (A ∪ C) B := by
  have hD : (A ∪ B) ∩ C ⊆ A := by
    rintro x ⟨hx | hx, hxc⟩
    · exact hx
    · exact hBC ⟨hx, hxc⟩
  have hK : ∀ c, MeasurableSet[coordinateSigma C] c →
      μ⟦c | coordinateSigma (A ∪ B)⟧ =ᵐ[μ] μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ :=
    fun c hc => condExp_ae_eq_of_condIndepIndexSets' h2 (stronglyMeasurable_indicator_one hc)
      (integrable_indicator_one hc)
  have hgA : ∀ c : Set (S → Ω),
      StronglyMeasurable[coordinateSigma A] (μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧) :=
    fun c => stronglyMeasurable_condExp.mono (coordinateSigma_mono hD)
  have hgC : ∀ c : Set (S → Ω),
      StronglyMeasurable[coordinateSigma C] (μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧) :=
    fun c => stronglyMeasurable_condExp.mono (coordinateSigma_mono Set.inter_subset_right)
  have hAB_le : coordinateSigma (Ω := Ω) A ≤ coordinateSigma (A ∪ B) :=
    coordinateSigma_mono Set.subset_union_left
  have hBA_le : coordinateSigma (Ω := Ω) B ≤ coordinateSigma (A ∪ B) :=
    coordinateSigma_mono Set.subset_union_right
  have hP : ∀ (T : Set S) (b c : Set (S → Ω)), MeasurableSet[coordinateSigma T] b →
      coordinateSigma (Ω := Ω) T ≤ coordinateSigma (A ∪ B) → MeasurableSet[coordinateSigma C] c →
      μ[b.indicator (fun _ => (1 : ℝ)) * c.indicator (fun _ => (1 : ℝ)) |
          coordinateSigma (A ∪ B)] =ᵐ[μ]
        b.indicator (fun _ => (1 : ℝ)) * μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ := by
    intro T b c hb hT hc
    refine (condExp_mul_of_stronglyMeasurable_left
      ((stronglyMeasurable_indicator_one hb).mono hT)
      (integrable_indicator_one_mul (coordinateSigma_le T b hb) (integrable_indicator_one hc))
      (integrable_indicator_one hc)).trans ?_
    filter_upwards [hK c hc] with x hx
    simp only [Pi.mul_apply, hx]
  refine ⟨?_, ?_, ?_⟩
  · refine condIndepIndexSets_of_forall fun c hc => ?_
    have e1 : μ⟦c | coordinateSigma B⟧ =ᵐ[μ]
        μ[μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ | coordinateSigma B] :=
      (condExp_condExp_of_le hBA_le (coordinateSigma_le _)).symm.trans
        (condExp_congr_ae (hK c hc))
    have e2 := condExp_ae_eq_of_condIndepIndexSets hAB (hgA c) integrable_condExp
    have e3 := condExp_ae_eq_of_condIndepIndexSets' h1 (hgC c) integrable_condExp
    exact ⟨_, stronglyMeasurable_condExp.mono (coordinateSigma_mono
      (fun x hx => ⟨hx.1.2, hx.2⟩ : (A ∩ B) ∩ C ⊆ B ∩ C)), e1.trans (e2.trans e3)⟩
  · refine condIndepIndexSets_of_union fun b c hb hc => ?_
    have e1 : μ[b.indicator (fun _ => (1 : ℝ)) * c.indicator (fun _ => (1 : ℝ)) |
        coordinateSigma A] =ᵐ[μ] μ[b.indicator (fun _ => (1 : ℝ)) *
          μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ | coordinateSigma A] :=
      (condExp_condExp_of_le hAB_le (coordinateSigma_le _)).symm.trans
        (condExp_congr_ae (hP B b c hb hBA_le hc))
    have e2 : μ[b.indicator (fun _ => (1 : ℝ)) * μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ |
        coordinateSigma A] =ᵐ[μ]
          μ⟦b | coordinateSigma A⟧ * μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ :=
      condExp_mul_of_stronglyMeasurable_right (hgA c)
        (integrable_indicator_one_mul (coordinateSigma_le B b hb) integrable_condExp)
        (integrable_indicator_one hb)
    have e3 := condExp_ae_eq_of_condIndepIndexSets' hAB (stronglyMeasurable_indicator_one hb)
      (integrable_indicator_one hb)
    have e4 : μ⟦b | coordinateSigma A⟧ * μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ =ᵐ[μ]
        μ⟦b | coordinateSigma (A ∩ B)⟧ * μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ := by
      filter_upwards [e3] with x hx
      simp only [Pi.mul_apply, hx]
    refine ⟨_, ?_, e1.trans (e2.trans e4)⟩
    refine (stronglyMeasurable_condExp.mono (coordinateSigma_mono ?_)).mul
      (stronglyMeasurable_condExp.mono (coordinateSigma_mono ?_))
    · exact fun x hx => ⟨hx.1, Or.inl hx.2⟩
    · exact fun x hx => ⟨hD hx, Or.inr hx.2⟩
  · refine CondIndepIndexSets.symm (condIndepIndexSets_of_union fun a c ha hc => ?_)
    have e1 : μ[a.indicator (fun _ => (1 : ℝ)) * c.indicator (fun _ => (1 : ℝ)) |
        coordinateSigma B] =ᵐ[μ] μ[a.indicator (fun _ => (1 : ℝ)) *
          μ⟦c | coordinateSigma ((A ∪ B) ∩ C)⟧ | coordinateSigma B] :=
      (condExp_condExp_of_le hBA_le (coordinateSigma_le _)).symm.trans
        (condExp_congr_ae (hP A a c ha hAB_le hc))
    have e2 := condExp_ae_eq_of_condIndepIndexSets hAB
      ((stronglyMeasurable_indicator_one ha).mul (hgA c))
      (integrable_indicator_one_mul (coordinateSigma_le A a ha) integrable_condExp)
    refine ⟨_, stronglyMeasurable_condExp.mono (coordinateSigma_mono ?_), e1.trans e2⟩
    exact fun x hx => ⟨hx.2, Or.inl hx.1⟩

end Coordinates

end B0182
