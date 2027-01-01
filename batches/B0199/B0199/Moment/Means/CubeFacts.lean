module

public import B0199.Moment.Means.ColourData
public import B0199.Moment.Means.BoxValue

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem cubeCorner_false (t₀ t₁ : ActiveTuple m D.F) : cubeCorner t₀ t₁ (fun _ => false) = t₀ := by
  funext s
  simp [cubeCorner]

theorem cubeCorner_true (t₀ t₁ : ActiveTuple m D.F) : cubeCorner t₀ t₁ (fun _ => true) = t₁ := by
  funext s
  simp [cubeCorner]

theorem cubeCorner_apply (t₀ t₁ : ActiveTuple m D.F) (E : Cube (Position m)) (s : Position m) :
    cubeCorner t₀ t₁ E s = if E s then t₁ s else t₀ s := rfl

theorem prefixTuple_eq_cubeCorner (t₀ t₁ : ActiveTuple m D.F) (ε : Fin (m - 2) → Bool)
    (β : Bool) :
    prefixTuple (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i))
      (if β then t₁ (posA m) else t₀ (posA m)) (if β then t₁ (posB m) else t₀ (posB m)) ε =
      cubeCorner t₀ t₁ (corner ε β β) := by
  funext s
  rcases s with i | j
  · by_cases hε : ε i <;> simp [prefixTuple, cubeCorner, corner, hε]
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · cases β <;> simp [prefixTuple, cubeCorner, corner, posA]
    · cases β <;> simp [prefixTuple, cubeCorner, corner, posB]

theorem tuples_ne (fr : Shape D d m) {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier}
    {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple m D.F} (hxy : apart fr.prefixAxes x y)
    (har : a ≠ r) (hbs : b ≠ s) (ht₀ : fr.tupleAt x a b = some t₀)
    (ht₁ : fr.tupleAt y r s = some t₁) : ∀ u, t₀ u ≠ t₁ u := by
  rw [tupleAt_eq_some_iff] at ht₀ ht₁
  intro u heq
  rcases u with i | j
  · have h0 := ht₀.1 i
    rw [heq] at h0
    exact (apart_axisList_iff (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) x
      y).mp hxy i (padding_injective h0 (ht₁.1 i))
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have h0 := ht₀.2.1
      have e : t₀ (posA m) = t₁ (posA m) := heq
      rw [e] at h0
      exact har (padding_injective h0 ht₁.2.1)
    · have h0 := ht₀.2.2
      have e : t₀ (posB m) = t₁ (posB m) := heq
      rw [e] at h0
      exact hbs (padding_injective h0 ht₁.2.2)

theorem scalar_separating_eq {fr : Shape D d m} {t t' : ActiveTuple m D.F}
    (h : fr.table t = fr.table t') (P : fr.TablePosition) {g : Gal(D.L/D.F)}
    (hg : g ∈ fr.separators) :
    sectionScalar d (fr.primeAt t P) 1 g = sectionScalar d (fr.primeAt t' P) 1 g := by
  have e := congrArg (fun T => (T P P).scalar.separating 1 ⟨g, hg⟩) h
  simpa [Shape.table, Shape.fixedPlaceTable, sectionEntry] using e

theorem scalar_old_eq {fr : Shape D d m} {t t' : ActiveTuple m D.F}
    (h : fr.table t = fr.table t') (P : fr.TablePosition) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v) {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L v) :
    sectionScalar d (fr.primeAt t P) 1 g = sectionScalar d (fr.primeAt t' P) 1 g := by
  have e := congrArg (fun T => (T P P).scalar.localValue v 1 ⟨g, hg⟩) h
  simpa [Shape.table, Shape.fixedPlaceTable, sectionEntry, hv] using e

theorem candidates_distinct {fr : Shape D d m} {spec : fr.Specification}
    {t₀ t₁ : ActiveTuple m D.F} (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (hne : ∀ u, t₀ u ≠ t₁ u) (u u' : Position m) (ν ν' : Bool)
    (h : (if ν then t₁ u else t₀ u) = (if ν' then t₁ u' else t₀ u')) : u = u' ∧ ν = ν' := by
  classical
  by_cases huu : u = u'
  · subst huu
    refine ⟨rfl, ?_⟩
    cases ν <;> cases ν'
    · rfl
    · exact absurd h (by simpa using hne u)
    · exact absurd h (by simpa using (hne u).symm)
    · rfl
  · let E : Cube (Position m) := Function.update (fun _ => ν') u ν
    have hEu : E u = ν := Function.update_self _ _ _
    have hEu' : E u' = ν' := by
      simp only [E]
      rw [Function.update_of_ne (Ne.symm huu)]
    have hinj := (hall E).1.2.2.1
    have e : fr.primeAt (cubeCorner t₀ t₁ E) (.inr u) =
        fr.primeAt (cubeCorner t₀ t₁ E) (.inr u') := by
      simp only [Shape.primeAt, cubeCorner_apply, hEu, hEu']
      exact h
    exact absurd (Sum.inr_injective (hinj e)) huu

theorem inactive_ne_candidate {fr : Shape D d m} {spec : fr.Specification}
    {t₀ t₁ : ActiveTuple m D.F} (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    {q : PrimeIdeal D.F} (hq : q ∈ fr.inactive) (u : Position m) (ν : Bool) :
    q ≠ if ν then t₁ u else t₀ u := by
  intro h
  have hinj := (hall fun _ => ν).1.2.2.1
  have e : fr.primeAt (cubeCorner t₀ t₁ fun _ => ν) (.inl ⟨q, hq⟩) =
      fr.primeAt (cubeCorner t₀ t₁ fun _ => ν) (.inr u) := by
    simp only [Shape.primeAt, cubeCorner_apply]
    exact h
  exact Sum.inl_ne_inr (hinj e)

theorem inactive_not_enlarged {fr : Shape D d m} {spec : fr.Specification}
    {t : ActiveTuple m D.F} (ht : fr.SatisfiesFixed spec t) {q : PrimeIdeal D.F}
    (hq : q ∈ fr.inactive) : q ∉ enlargedSet D := by
  have h := ht.1.2.2.2
  have hq' : q ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
    rw [h]
    exact hq
  exact hq'.1

theorem candidate_mem {fr : Shape D d m} {spec : fr.Specification}
    {t₀ t₁ : ActiveTuple m D.F} (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (u : Position m) (ν : Bool) :
    (if ν then t₁ u else t₀ u) ∈ candP D m fr.H (fr.record u) := by
  have h := (hall fun _ => ν).1.1 u
  exact h

theorem colourOf_facts {fr : Shape D d m} {z : Xi D d.lattice (m - 2)} {rec : GridRecord D m}
    {J : ℕ} {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {e e' : PrimeIdeal D.F}
    {hc : IsControlConfiguration fr P₀ P₁} [NumberField (controlField fr P₀ P₁)]
    (h : colourOf fr z rec J P₀ P₁ e hc = colourOf fr z rec J P₀ P₁ e' hc) :
    classCode (controlField fr P₀ P₁) J e = classCode (controlField fr P₀ P₁) J e' ∧
      (∀ g ∈ fr.separators, controlAt fr z rec P₀ P₁ e g = controlAt fr z rec P₀ P₁ e' g) ∧
      (∀ v : OldIndex D, (∀ i, ∀ g ∈ decomposition D.L v.place,
          fr.prefixDifference P₀ P₁ i g = 0) →
        ∀ g ∈ decomposition D.L v.place,
          controlAt fr z rec P₀ P₁ e g = controlAt fr z rec P₀ P₁ e' g) ∧
      (∀ q ∈ fr.inactive,
        controlAt fr z rec P₀ P₁ e (selPhi D q) = controlAt fr z rec P₀ P₁ e' (selPhi D q)) ∧
      ∀ i (ν : Bool),
        controlAt fr z rec P₀ P₁ e (selTau D (if ν then P₁ i else P₀ i)) =
          controlAt fr z rec P₀ P₁ e' (selTau D (if ν then P₁ i else P₀ i)) ∧
        controlAt fr z rec P₀ P₁ e (selPhi D (if ν then P₁ i else P₀ i)) =
          controlAt fr z rec P₀ P₁ e' (selPhi D (if ν then P₁ i else P₀ i)) := by
  unfold colourOf at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun g hg => congrFun h2 ⟨g, hg⟩, fun v hv g hg => ?_, fun q hq => congrFun h4 ⟨q, hq⟩,
    fun i ν => Prod.ext_iff.mp (congrFun (congrFun h5 i) ν)⟩
  have e3 := congrFun h3 v
  simp only [dite_eq_left hv, Option.some.injEq] at e3
  exact congrFun (Subtype.ext_iff.mp e3) ⟨g, hg⟩

end B0199.Moment.Means
