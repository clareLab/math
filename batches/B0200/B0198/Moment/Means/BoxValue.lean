module

public import B0198.Moment.Means.TupleSpecifications
public import B0198.Moment.Means.BoxIdentity

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

open scoped Classical in
def boxSum (fr : CubeFrame D) (Tabs : Finset (Position fr → Position fr → TableEntry fr))
    (Cols : Finset (fr.StrictLabel 2)) (Labs : Finset (fr.StrictLabel 3))
    (Lifts : Finset (fr.StrictLabel (fr.k + 1))) (m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  ∑ τ ∈ Tabs, ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs, ∑ s ∈ (range (m + 1)).powerset.erase ∅,
    ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
      expansionCoefficient s * specifiedPhase fr ⟨τ, ℓ₂, ℓ₃, List.ofFn ℓ⟩ F₀ x a b

theorem labelledRepresentative_eq (hinj : StrictLabelInjective) (fr : CubeFrame D)
    (t : ActiveTuple fr.k D.F) (ht : fr.IsAdmissible t)
    {c : Gal(D.L/D.F) → Residue D fr.d.lattice 3} (hc : c ∈ representatives fr.d 3 (fr.twistAt t)) :
    fr.labelledRepresentative t 3 (fr.strictLabel 3 t c) = c := by
  have h := Classical.epsilon_spec (p := fun θ => θ ∈ representatives fr.d 3 (fr.twistAt t) ∧
    fr.strictLabel 3 t θ = fr.strictLabel 3 t c) ⟨c, hc, rfl⟩
  exact hinj D fr t 3 (by norm_num) ht _ h.1 c hc h.2

theorem table_eq_of_satisfies {fr : CubeFrame D} {t : ActiveTuple fr.k D.F}
    {spec : Specification fr} (h : fr.SatisfiesFixed spec t) : spec.table = tableOf fr t :=
  funext fun P => funext fun Q => ((h.2.1 P Q).symm)

open scoped Classical in
theorem boxSum_of_tuple (hinj : StrictLabelInjective) (hlift : LiftLabelCount)
    (fr : CubeFrame D) (Tabs : Finset (Position fr → Position fr → TableEntry fr))
    (Cols : Finset (fr.StrictLabel 2)) (Labs : Finset (fr.StrictLabel 3))
    (Lifts : Finset (fr.StrictLabel (fr.k + 1))) (m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier)
    (t : ActiveTuple fr.k D.F) (hxt : fr.tupleAt x a b = some t) (ht : fr.IsAdmissible t)
    (hsub : ∀ c ∈ fullThree fr t, liftLabels fr t c ⊆ Lifts)
    (hbound : ∀ c ∈ fullThree fr t, (liftLabels fr t c).card ≤ 2 ^ m) :
    boxSum fr Tabs Cols Labs Lifts m F₀ x a b =
      if tableOf fr t ∈ Tabs then
        ∑ c ∈ (fullThree fr t).filter (fun c => fr.strictLabel 2 t (reduceThree fr c) ∈ Cols ∧
            fr.strictLabel 3 t c ∈ Labs),
          (if HasLift fr.d 3 (fr.k + 1) (fr.twistAt t) c then
            toComplex (phaseValue fr.d (fr.twistAt t) (fr.k + 1) F₀ c) else 0)
      else 0 := by
  have hval : ∀ spec : Specification fr, specifiedPhase fr spec F₀ x a b =
      if fr.SatisfiesFixed spec t then
        toComplex (phaseValue fr.d (fr.twistAt t) (fr.k + 1) F₀
          (fr.labelledRepresentative t 3 spec.label)) else 0 := by
    intro spec
    unfold specifiedPhase
    rw [hxt]
  have hτ : ∀ τ ∈ Tabs, τ ≠ tableOf fr t → ∀ ℓ₂ ℓ₃ (l : List (fr.StrictLabel (fr.k + 1))),
      specifiedPhase fr ⟨τ, ℓ₂, ℓ₃, l⟩ F₀ x a b = 0 := by
    intro τ _ hne ℓ₂ ℓ₃ l
    rw [hval]
    refine ite_eq_right fun h => absurd (table_eq_of_satisfies h) hne
  unfold boxSum
  by_cases hT : tableOf fr t ∈ Tabs
  · rw [ite_eq_left hT, Finset.sum_eq_single_of_mem _ hT]
    · simp_rw [hval]
      rw [specification_sum_eq fr hinj hlift t ht Cols Labs Lifts m hsub hbound
        (fun ℓ₃ => toComplex (phaseValue fr.d (fr.twistAt t) (fr.k + 1) F₀
          (fr.labelledRepresentative t 3 ℓ₃)))]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc3 : c ∈ representatives fr.d 3 (fr.twistAt t) := by
        have := (Finset.mem_filter.mp hc).1
        simp only [fullThree, Finset.mem_filter, Set.Finite.mem_toFinset] at this
        exact this.1
      rw [labelledRepresentative_eq hinj fr t ht hc3]
    · intro τ hτT hne
      refine Finset.sum_eq_zero fun ℓ₂ _ => Finset.sum_eq_zero fun ℓ₃ _ =>
        Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_
      rw [hτ τ hτT hne, mul_zero]
  · rw [ite_eq_right hT]
    refine Finset.sum_eq_zero fun τ hτT => ?_
    refine Finset.sum_eq_zero fun ℓ₂ _ => Finset.sum_eq_zero fun ℓ₃ _ =>
      Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_
    rw [hτ τ hτT (fun h => hT (h ▸ hτT)), mul_zero]

theorem boxSum_of_none (fr : CubeFrame D)
    (Tabs : Finset (Position fr → Position fr → TableEntry fr))
    (Cols : Finset (fr.StrictLabel 2)) (Labs : Finset (fr.StrictLabel 3))
    (Lifts : Finset (fr.StrictLabel (fr.k + 1))) (m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier)
    (hxt : fr.tupleAt x a b = none) : boxSum fr Tabs Cols Labs Lifts m F₀ x a b = 0 := by
  unfold boxSum
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun ℓ₂ _ => Finset.sum_eq_zero
    fun ℓ₃ _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_
  unfold specifiedPhase
  rw [hxt, mul_zero]

theorem boxSum_of_not_admissible (fr : CubeFrame D)
    (Tabs : Finset (Position fr → Position fr → TableEntry fr))
    (Cols : Finset (fr.StrictLabel 2)) (Labs : Finset (fr.StrictLabel 3))
    (Lifts : Finset (fr.StrictLabel (fr.k + 1))) (m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier)
    (t : ActiveTuple fr.k D.F) (hxt : fr.tupleAt x a b = some t) (ht : ¬ fr.IsAdmissible t) :
    boxSum fr Tabs Cols Labs Lifts m F₀ x a b = 0 := by
  unfold boxSum
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun ℓ₂ _ => Finset.sum_eq_zero
    fun ℓ₃ _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_
  unfold specifiedPhase
  rw [hxt]
  simp only
  rw [ite_eq_right fun h => ht h.1, mul_zero]

end B0198.Moment.Means
