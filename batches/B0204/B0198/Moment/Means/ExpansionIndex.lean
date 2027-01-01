module

public import B0198.Moment.Means.TwistTotals
public import B0198.Moment.Means.BoxValue

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

theorem boxSum_of_table_not_mem (fr : CubeFrame D)
    (Tabs : Finset (Position fr → Position fr → TableEntry fr))
    (Cols : Finset (fr.StrictLabel 2)) (Labs : Finset (fr.StrictLabel 3))
    (Lifts : Finset (fr.StrictLabel (fr.k + 1))) (m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier)
    (t : ActiveTuple fr.k D.F) (hxt : fr.tupleAt x a b = some t) (hT : tableOf fr t ∉ Tabs) :
    boxSum fr Tabs Cols Labs Lifts m F₀ x a b = 0 := by
  unfold boxSum
  refine Finset.sum_eq_zero fun τ hτ => Finset.sum_eq_zero fun ℓ₂ _ => Finset.sum_eq_zero
    fun ℓ₃ _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_
  unfold specifiedPhase
  rw [hxt]
  simp only
  refine (congrArg (fun z => expansionCoefficient s * z) (ite_eq_right fun h => hT ?_)).trans
    (mul_zero _)
  rw [show tableOf fr t = τ from funext fun P => funext fun Q => h.2.1 P Q]
  exact hτ

theorem sum_mul_sum_three {ρ P A B : Type} [Fintype P] [Fintype A] [Fintype B] (J : Finset ρ)
    (κ : ρ → ℂ) (g : ρ → P → A → B → ℂ) :
    ∑ r ∈ J, κ r * ∑ p, ∑ a, ∑ b, g r p a b = ∑ p, ∑ a, ∑ b, ∑ r ∈ J, κ r * g r p a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

section Index

variable (d : LowDatum D) (k X R : ℕ)

abbrev SpecData (x : FrameData D k) :=
  (Position (mkFrame d k X x) → Position (mkFrame d k X x) → TableEntry (mkFrame d k X x)) ×
    (mkFrame d k X x).StrictLabel 2 × (mkFrame d k X x).StrictLabel 3 ×
      Σ s : Finset ℕ, (Fin s.card → (mkFrame d k X x).StrictLabel ((mkFrame d k X x).k + 1))

open scoped Classical in
def relevantTuples (x : FrameData D k) : Finset (ActiveTuple k D.F) :=
  (candTuples (mkFrame d k X x)).filter fun t =>
    (mkFrame d k X x).IsAdmissible t ∧ tableOf (mkFrame d k X x) t ∈ tableSet d k X R x

open scoped Classical in
def liftSetOf (x : FrameData D k) :
    Finset ((mkFrame d k X x).StrictLabel ((mkFrame d k X x).k + 1)) :=
  (relevantTuples d k X R x).biUnion fun t =>
    (fullThree (mkFrame d k X x) t).biUnion fun c => liftLabels (mkFrame d k X x) t c

def liftExponent (x : FrameData D k) : ℕ :=
  Nat.log 2 ((relevantTuples d k X R x).sup fun t =>
    (fullThree (mkFrame d k X x) t).sup fun c => (liftLabels (mkFrame d k X x) t c).card)

variable (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})

open scoped Classical in
def specSet (x : FrameData D k) : Finset (SpecData d k X x) :=
  (tableSet_finite d k X hfin R x).toFinset ×ˢ ((columnSet_finite d k X hfin x).toFinset ×ˢ
    ((labelSet_finite d k X hfin x).toFinset ×ˢ
      (((range (liftExponent d k X R x + 1)).powerset.erase ∅).sigma fun s =>
        Fintype.piFinset fun _ : Fin s.card => liftSetOf d k X R x)))

def specIndex : Finset (Σ x : FrameData D k, SpecData d k X x) :=
  (frameSet_finite d k X hfin).toFinset.sigma (specSet d k X R hfin)

variable {d k X R hfin}

theorem card_liftLabels_le (hlift : LiftLabelCount) {x : FrameData D k}
    {t : ActiveTuple k D.F} (ht : t ∈ relevantTuples d k X R x)
    {c : Gal(D.L/D.F) → Residue D d.lattice 3} (hc : c ∈ fullThree (mkFrame d k X x) t) :
    (liftLabels (mkFrame d k X x) t c).card ≤ 2 ^ liftExponent d k X R x := by
  classical
  have hadm : (mkFrame d k X x).IsAdmissible t := (Finset.mem_filter.mp ht).2.1
  have hc3 : c ∈ representatives d 3 ((mkFrame d k X x).twistAt t) := by
    have := hc
    simp only [fullThree, Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact this.1
  have hle : (liftLabels (mkFrame d k X x) t c).card ≤ (relevantTuples d k X R x).sup fun t =>
      (fullThree (mkFrame d k X x) t).sup fun c => (liftLabels (mkFrame d k X x) t c).card :=
    le_trans (Finset.le_sup (f := fun c => (liftLabels (mkFrame d k X x) t c).card) hc)
      (Finset.le_sup (f := fun t => (fullThree (mkFrame d k X x) t).sup
        fun c => (liftLabels (mkFrame d k X x) t c).card) ht)
  rcases liftLabels_card (mkFrame d k X x) hlift t hadm hc3 with h0 | ⟨e, he⟩
  · rw [h0]
    exact Nat.zero_le _
  · rw [he] at hle ⊢
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_log_of_pow_le (by norm_num) hle)

theorem subset_liftSetOf {x : FrameData D k} {t : ActiveTuple k D.F}
    (ht : t ∈ relevantTuples d k X R x) {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    (hc : c ∈ fullThree (mkFrame d k X x) t) :
    liftLabels (mkFrame d k X x) t c ⊆ liftSetOf d k X R x := by
  classical
  intro ℓ hℓ
  unfold liftSetOf
  exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨c, hc, hℓ⟩⟩

theorem boxSum_eq_tupleValue (hinj : StrictLabelInjective) (hlift : LiftLabelCount)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : FrameData D k) (p : Points (mkFrame d k X x).prefixAxes)
    (a : (mkFrame d k X x).axisA.carrier) (b : (mkFrame d k X x).axisB.carrier) :
    boxSum (mkFrame d k X x) (tableSet_finite d k X hfin R x).toFinset
      (columnSet_finite d k X hfin x).toFinset (labelSet_finite d k X hfin x).toFinset
      (liftSetOf d k X R x) (liftExponent d k X R x) F₀ p a b =
      tupleValue (mkFrame d k X x) (tupleBox d k X R F₀ x) p a b := by
  classical
  unfold tupleValue
  split
  next t hxt =>
    by_cases ha : (mkFrame d k X x).IsAdmissible t
    · by_cases hT : tableOf (mkFrame d k X x) t ∈ tableSet d k X R x
      · have hrel : t ∈ relevantTuples d k X R x := by
          unfold relevantTuples
          exact Finset.mem_filter.mpr ⟨(mem_candTuples _ t).mpr
            (isCandidateTuple_of_tupleAt _ hxt), ha, hT⟩
        rw [boxSum_of_tuple hinj hlift (mkFrame d k X x) (tableSet_finite d k X hfin R x).toFinset
          (columnSet_finite d k X hfin x).toFinset (labelSet_finite d k X hfin x).toFinset
          (liftSetOf d k X R x) (liftExponent d k X R x) F₀ p a b t hxt ha
          (fun c hc => subset_liftSetOf hrel hc) (fun c hc => card_liftLabels_le hlift hrel hc),
          ite_eq_left ((Set.Finite.mem_toFinset (tableSet_finite d k X hfin R x)).mpr hT)]
        unfold tupleBox
        rw [ite_eq_left ⟨ha, hT⟩]
        refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun c _ => rfl
        rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      · rw [boxSum_of_table_not_mem (mkFrame d k X x) (tableSet_finite d k X hfin R x).toFinset
          (columnSet_finite d k X hfin x).toFinset (labelSet_finite d k X hfin x).toFinset
          (liftSetOf d k X R x) (liftExponent d k X R x) F₀ p a b t hxt
          (fun h => hT ((Set.Finite.mem_toFinset (tableSet_finite d k X hfin R x)).mp h))]
        unfold tupleBox
        rw [ite_eq_right fun h => hT h.2]
    · rw [boxSum_of_not_admissible (mkFrame d k X x) (tableSet_finite d k X hfin R x).toFinset
        (columnSet_finite d k X hfin x).toFinset (labelSet_finite d k X hfin x).toFinset
        (liftSetOf d k X R x) (liftExponent d k X R x) F₀ p a b t hxt ha]
      unfold tupleBox
      rw [ite_eq_right fun h => ha h.1]
  next hxt =>
    exact boxSum_of_none (mkFrame d k X x) (tableSet_finite d k X hfin R x).toFinset
      (columnSet_finite d k X hfin x).toFinset (labelSet_finite d k X hfin x).toFinset
      (liftSetOf d k X R x) (liftExponent d k X R x) F₀ p a b hxt

theorem specSet_sum (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+
      B0198.Cohomology.Circle) (x : FrameData D k) (p : Points (mkFrame d k X x).prefixAxes)
    (a : (mkFrame d k X x).axisA.carrier) (b : (mkFrame d k X x).axisB.carrier) :
    ∑ r ∈ specSet d k X R hfin x, expansionCoefficient r.2.2.2.1 *
        specifiedPhase (mkFrame d k X x) ⟨r.1, r.2.1, r.2.2.1, List.ofFn r.2.2.2.2⟩ F₀ p a b =
      boxSum (mkFrame d k X x) (tableSet_finite d k X hfin R x).toFinset
        (columnSet_finite d k X hfin x).toFinset (labelSet_finite d k X hfin x).toFinset
        (liftSetOf d k X R x) (liftExponent d k X R x) F₀ p a b := by
  classical
  unfold specSet boxSum
  simp only [Finset.sum_product, Finset.sum_sigma]

theorem sum_expansion_eq (hinj : StrictLabelInjective) (hlift : LiftLabelCount)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle) :
    ∑ i : specIndex d k X R hfin, expansionCoefficient i.1.2.2.2.2.1 *
        ∑ p, ∑ a, ∑ b, specifiedPhase (mkFrame d k X i.1.1)
          ⟨i.1.2.1, i.1.2.2.1, i.1.2.2.2.1, List.ofFn i.1.2.2.2.2.2⟩ F₀ p a b =
      ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ candTuples (mkFrame d k X x),
        tupleBox d k X R F₀ x t := by
  classical
  refine (Finset.sum_coe_sort (specIndex d k X R hfin) fun q => expansionCoefficient
    q.2.2.2.2.1 * ∑ p, ∑ a, ∑ b, specifiedPhase (mkFrame d k X q.1)
      ⟨q.2.1, q.2.2.1, q.2.2.2.1, List.ofFn q.2.2.2.2.2⟩ F₀ p a b).trans ?_
  unfold specIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  refine (sum_mul_sum_three (specSet d k X R hfin x)
    (fun r => expansionCoefficient r.2.2.2.1) (fun r p a b => specifiedPhase (mkFrame d k X x)
      ⟨r.1, r.2.1, r.2.2.1, List.ofFn r.2.2.2.2⟩ F₀ p a b)).trans ?_
  simp only [specSet_sum]
  refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
    fun b _ => boxSum_eq_tupleValue (hfin := hfin) hinj hlift F₀ x p a b).trans ?_
  exact sum_points_eq_sum_tuples (mkFrame d k X x) (tupleBox d k X R F₀ x) _
    (fun t ht _ => (mem_candTuples _ t).mpr ht) (fun t ht => (mem_candTuples _ t).mp ht)

end Index

end B0198.Moment.Means
