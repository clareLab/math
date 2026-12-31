module

public import B0198.Moment.Cube.Defs

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open B0198.Cohomology hiding Place

variable {D : Datum}

theorem phaseValue_eq_of_lift (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (hj : 8 ≤ j)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) (hRP : Statements.RelativePhase)
    (c : Gal(D.L/D.F) → Residue D d.lattice 3) (hP : PairingLaws d a j)
    (hC : ConditionLaws d a j hP) (hE : (pairingL d a j hP).IsExactLevel j)
    (l : Lift (conditionsL d a j hP hC) j (fun g => embed D d.lattice j (c g)))
    (z : relativeCycles (localL D.F D.L)) (hz : z.val = l.pair) :
    phaseValue d a j F₀ c = F₀ (QuotientAddGroup.mk z) := by
  obtain ⟨z', hz', -, hF, -⟩ := hRP _ _ _ (localL D.F D.L) (pairingL d a j hP)
    (conditionsL d a j hP hC) F₀ j hj hE _ l
  have e : z' = z := Subtype.ext (hz'.trans hz.symm)
  subst e
  rw [hF]
  unfold phaseValue
  split_ifs
  rfl

open scoped Classical in
theorem halfCount_eq_of_pair {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (w : relativeCycles (localL F L)) (p : Bool → PrimeIdeal F)
    (hne : p false ≠ p true)
    (hb : ∀ v : Place F, (∀ l, v ≠ .inl (p l)) → IsBoundary (w.val.2 v)) :
    halfCount w = ∑ l : Bool,
      (if IsBoundary (w.val.2 (.inl (p l))) then 0 else ((1 / 2 : ℚ) : Circle)) := by
  have hs : (Function.support fun v : Place F =>
      if v ∈ localSupport w then ((1 / 2 : ℚ) : Circle) else 0) ⊆
      ↑({.inl (p false), .inl (p true)} : Finset (Place F)) := by
    intro v hv
    by_contra hn
    apply hv
    have hv' : ∀ l, v ≠ .inl (p l) := by
      intro l e
      apply hn
      cases l <;> simp [e]
    have : v ∉ localSupport w := fun h => h (hb v hv')
    simp [this]
  unfold halfCount
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_pair (by simpa using hne),
    Fintype.sum_bool]
  have key : ∀ v : Place F, (if v ∈ localSupport w then ((1 / 2 : ℚ) : Circle) else 0) =
      if IsBoundary (w.val.2 v) then 0 else ((1 / 2 : ℚ) : Circle) := by
    intro v
    by_cases h : IsBoundary (w.val.2 v)
    · have : v ∉ localSupport w := fun hv => hv h
      simp [this, h]
    · have : v ∈ localSupport w := h
      simp [this, h]
  rw [key, key, add_comm]

theorem supported_of_pair {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (w : relativeCycles (localL F L)) (p : Bool → PrimeIdeal F)
    (hodd : ∀ l, (2 : 𝓞 F) ∉ (p l).asIdeal) (hg : w.val.1 = 0)
    (h2 : ∀ v, IsBoundary (w.val.2 v + w.val.2 v))
    (hb : ∀ v : Place F, (∀ l, v ≠ .inl (p l)) → IsBoundary (w.val.2 v)) :
    Supported (oddPlaces F) w := by
  have hsub : localSupport w ⊆ {v | ∃ l, v = .inl (p l)} := by
    intro v hv
    by_contra hn
    exact hv (hb v fun l e => hn ⟨l, e⟩)
  refine ⟨hg, ?_, ?_, h2⟩
  · refine Set.Finite.subset ((Set.finite_range fun l : Bool => (Sum.inl (p l) : Place F))) ?_
    intro v hv
    obtain ⟨l, e⟩ := hsub hv
    exact ⟨l, e.symm⟩
  · intro v hv
    obtain ⟨l, rfl⟩ := hsub hv
    exact hodd l

theorem circle_half_val (x : ZMod 2) :
    ((((x.val : ℚ) / 2 : ℚ)) : Circle) = if x = 0 then 0 else ((1 / 2 : ℚ) : Circle) := by
  have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h01 x with rfl | rfl
  · simp
  · have e : (1 : ZMod 2).val = 1 := rfl
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    rw [e]
    simp [h1]

open scoped Classical in
theorem sum_phaseValue_eq_of_cycles (d : LowDatum D) (j : ℕ) {ι : Type} [Fintype ι]
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) (hF₀ : IsHalfCountCharacter D.F D.L F₀)
    (a : ι → SquareClass D.F) (c : ι → Gal(D.L/D.F) → Residue D d.lattice 3) (s : ι → ℤ)
    (z : ι → relativeCycles (localL D.F D.L))
    (hz : ∀ i, phaseValue d (a i) j F₀ (c i) = F₀ (QuotientAddGroup.mk (z i)))
    (w : relativeCycles (localL D.F D.L)) (hw : ∑ i, s i • z i - w ∈ relativeBoundaries _)
    (p : Bool → PrimeIdeal D.F) (hne : p false ≠ p true)
    (hodd : ∀ l, (2 : 𝓞 D.F) ∉ (p l).asIdeal) (hg : w.val.1 = 0)
    (h2 : ∀ v, IsBoundary (w.val.2 v + w.val.2 v))
    (hb : ∀ v : Place D.F, (∀ l, v ≠ .inl (p l)) → IsBoundary (w.val.2 v))
    (e : Bool → ZMod 2) (he : ∀ l, IsBoundary (w.val.2 (.inl (p l))) ↔ e l = 0) :
    ∑ i, s i • phaseValue d (a i) j F₀ (c i) =
      ∑ l : Bool, ((((e l).val : ℚ) / 2 : ℚ) : Circle) := by
  have h1 : ∑ i, s i • phaseValue d (a i) j F₀ (c i) =
      F₀ (QuotientAddGroup.mk (∑ i, s i • z i)) := by
    change _ = F₀ (QuotientAddGroup.mk' _ (∑ i, s i • z i))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, hz]
    rfl
  have h3 : (QuotientAddGroup.mk (∑ i, s i • z i) : RelativeGroup (localL D.F D.L)) =
      QuotientAddGroup.mk w :=
    (QuotientAddGroup.eq_iff_sub_mem).mpr hw
  rw [h1, h3, hF₀ w (supported_of_pair w p hodd hg h2 hb), halfCount_eq_of_pair w p hne hb]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [circle_half_val]
  by_cases h : e l = 0
  · have hB := (he l).mpr h
    simp [hB, h]
  · have hB : ¬ IsBoundary (w.val.2 (.inl (p l))) := fun hb' => h ((he l).mp hb')
    simp [hB, h]

end B0198.Moment.Cube
