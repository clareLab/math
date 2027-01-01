module

public import B0198.Moment.Means.RestrictedMean
public import B0198.Moment.Means.ControlSections

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums

variable {D : Datum}

def prefixCondition (fr : CubeFrame D) (x y : Points fr.prefixAxes) (a : fr.axisA.carrier)
    (b : fr.axisB.carrier) : Prop :=
  ∃ (t : ActiveTuple fr.k D.F) (Q : Fin fr.k → PrimeIdeal D.F), fr.tupleAt x a b = some t ∧
    (∀ i, fr.prefixEntry y i = some (Q i)) ∧
    (∃ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t.1 i, Q i)) (fun i => twistDifference fr.d (t.1 i) (Q i)) f) ∧
    ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t.1 i, Q i)) (fun i => twistDifference fr.d (t.1 i) (Q i)) f →
      IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (t.1 i) (Q i)) f) t.2.1 ∧
      IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (t.1 i) (Q i)) f) t.2.2

theorem prefixCondition_of_corners (hpre : PrefixCocycleOfLiftsFixed) (fr : CubeFrame D)
    (spec : Specification fr) (hk : 7 ≤ fr.k) (hfirst : fr.IsFirstEligible spec.column)
    (hlifts : spec.lifts ≠ []) {x y : Points fr.prefixAxes} {a : fr.axisA.carrier}
    {b : fr.axisB.carrier} {t : ActiveTuple fr.k D.F} {Q : Fin fr.k → PrimeIdeal D.F}
    (h₀ : fr.tupleAt x a b = some t) (hy : ∀ i, fr.prefixEntry y i = some (Q i))
    (hne : ∀ i, t.1 i ≠ Q i)
    (hall : ∀ ε : Fin fr.k → Bool,
      fr.SatisfiesFixed spec (fun i => if ε i then Q i else t.1 i, t.2.1, t.2.2)) :
    prefixCondition fr x y a b := by
  obtain ⟨⟨f, hf, -⟩, hsplit⟩ := hpre D fr spec t.1 Q t.2.1 t.2.2 hk hfirst hlifts hne hall
  exact ⟨t, Q, h₀, hy, ⟨f, hf⟩, hsplit⟩

theorem isCubeRestriction_prefixCondition (hpre : PrefixCocycleOfLiftsFixed) (fr : CubeFrame D)
    (spec : Specification fr) (hk : 7 ≤ fr.k) (hfirst : fr.IsFirstEligible spec.column)
    (hlifts : spec.lifts ≠ []) : IsCubeRestriction fr spec (prefixCondition fr) := by
  intro x y a r b s t₀ t₁ hxy _ _ h₀ h₁ hall
  have hne := prefix_ne_of_apart fr hxy h₀ h₁
  rw [tupleAt_eq_some_iff] at h₀ h₁
  obtain ⟨hx, ha, hb⟩ := h₀
  obtain ⟨hy, hr, hs⟩ := h₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact prefixCondition_of_corners hpre fr spec hk hfirst hlifts (t := (t₀.1, t₀.2.1, t₀.2.2))
      ((tupleAt_eq_some_iff fr x a b _).mpr ⟨hx, ha, hb⟩) hy hne fun ε => hall (ε, false, false)
  · exact prefixCondition_of_corners hpre fr spec hk hfirst hlifts (t := (t₀.1, t₀.2.1, t₁.2.2))
      ((tupleAt_eq_some_iff fr x a s _).mpr ⟨hx, ha, hs⟩) hy hne fun ε => hall (ε, false, true)
  · exact prefixCondition_of_corners hpre fr spec hk hfirst hlifts (t := (t₀.1, t₁.2.1, t₀.2.2))
      ((tupleAt_eq_some_iff fr x r b _).mpr ⟨hx, hr, hb⟩) hy hne fun ε => hall (ε, true, false)
  · exact prefixCondition_of_corners hpre fr spec hk hfirst hlifts (t := (t₀.1, t₁.2.1, t₁.2.2))
      ((tupleAt_eq_some_iff fr x r s _).mpr ⟨hx, hr, hs⟩) hy hne fun ε => hall (ε, true, true)

end B0198.Moment.Means
