module

public import B0199.Moment.Cube.MissingCornerShape
public import B0199.Moment.Cube.SupportTransport
public import B0199.Moment.Cube.SampleBound
public import B0199.Moment.Cube.WindowSeparation
public import B0199.Moment.Cube.WindowFacts

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem cellOf_nonneg {F : Type} [Field F] [NumberField F] {H : ℝ} {q : PrimeIdeal F}
    (hq : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q) : 0 ≤ cellOf H q := by
  unfold cellOf
  simp only
  apply Int.floor_nonneg.mpr
  apply div_nonneg
  · apply Real.log_nonneg
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith
  · exact (Real.log_pos (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)])).le

open scoped Classical in
def relabel {m : ℕ} (x x' : ActiveTuple m D.F) (q : PrimeIdeal D.F) : PrimeIdeal D.F :=
  if h : ∃ s, x s = q then x' (Classical.choose h) else q

theorem relabel_of_not {m : ℕ} {x : ActiveTuple m D.F} (x' : ActiveTuple m D.F)
    (q : PrimeIdeal D.F) (h : ∀ s, x s ≠ q) : relabel x x' q = q := by
  unfold relabel
  exact dite_eq_right fun ⟨s, hs⟩ => h s hs

namespace Shape

variable {d : LowDatum D} {m : ℕ} (fr : Shape D d m)

theorem relabel_apply {x : ActiveTuple m D.F} (x' : ActiveTuple m D.F)
    (hadm : fr.IsAdmissible x) (s : Position m) : relabel x x' (x s) = x' s := by
  have h : ∃ s', x s' = x s := ⟨s, rfl⟩
  unfold relabel
  rw [dite_eq_left h]
  congr 1
  by_contra hne
  exact fr.ne_of_ne hadm hne (Classical.choose_spec h)

theorem bijOn_relabel {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') :
    Set.BijOn (relabel x x') (↑fr.inactive ∪ Set.range x) (↑fr.inactive ∪ Set.range x') := by
  have hni : ∀ q ∈ fr.inactive, ∀ s, x s ≠ q := fun q hq s e =>
    fr.ne_inactive hadm s (e ▸ hq)
  refine ⟨?_, ?_, ?_⟩
  · rintro q (hq | ⟨s, rfl⟩)
    · rw [relabel_of_not x' q (hni q hq)]
      exact Or.inl hq
    · rw [fr.relabel_apply x' hadm]
      exact Or.inr ⟨s, rfl⟩
  · rintro q₁ (h1 | ⟨s₁, rfl⟩) q₂ (h2 | ⟨s₂, rfl⟩) e
    · rwa [relabel_of_not x' _ (hni _ h1), relabel_of_not x' _ (hni _ h2)] at e
    · rw [relabel_of_not x' _ (hni _ h1), fr.relabel_apply x' hadm] at e
      exact (fr.ne_inactive hadm' s₂ (by rw [← e]; exact h1)).elim
    · rw [fr.relabel_apply x' hadm, relabel_of_not x' _ (hni _ h2)] at e
      exact (fr.ne_inactive hadm' s₁ (by rw [e]; exact h2)).elim
    · rw [fr.relabel_apply x' hadm, fr.relabel_apply x' hadm] at e
      by_cases hss : s₁ = s₂
      · rw [hss]
      · exact (fr.ne_of_ne hadm' hss e).elim
  · rintro q' (hq | ⟨s, rfl⟩)
    · exact ⟨q', Or.inl hq, relabel_of_not x' q' (hni q' hq)⟩
    · exact ⟨x s, Or.inr ⟨s, rfl⟩, fr.relabel_apply x' hadm s⟩

theorem regular_transport (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ}
    (hsplit : ∀ K ∈ Ks, ∀ I ∈ Is, ∀ s,
      (I (Real.log (Real.log fr.H))).1 ≤ cellLevel fr.H (cellOf fr.H (x s)) →
      cellLevel fr.H (cellOf fr.H (x s)) < (I (Real.log (Real.log fr.H))).2 →
      (IsSplitIn K (x' s) ↔ IsSplitIn K (x s)))
    (hreg : Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w fr.H (fr.twistAt x')) :
    Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w fr.H (fr.twistAt x) := by
  have hs := fr.supportSet_twistAt hsec hT hS hadm
  have hs' := fr.supportSet_twistAt hsec hT hS hadm'
  have hni : ∀ q ∈ fr.inactive, ∀ s, x s ≠ q := fun q hq s e =>
    fr.ne_inactive hadm s (e ▸ hq)
  refine regularP_transport (f := relabel x x')
    (by rw [hs, hs']; exact fr.bijOn_relabel hadm hadm') ?_ ?_ ?_ ?_ hreg
  · intro q hq
    rw [hs] at hq
    rcases hq with hq | ⟨s, rfl⟩
    · rw [relabel_of_not x' q (hni q hq)]
    · rw [fr.relabel_apply x' hadm]
      exact ⟨fun _ => (hadm'.1 s).2.2.1, fun _ => (hadm.1 s).2.2.1⟩
  · intro q hq hsm
    rw [hs] at hq
    rcases hq with hq | ⟨s, rfl⟩
    · rw [relabel_of_not x' q (hni q hq)]
    · exact absurd (hadm.1 s).2.2.1 (not_lt.mpr hsm)
  · intro q hq _
    rw [hs] at hq
    rcases hq with hq | ⟨s, rfl⟩
    · rw [relabel_of_not x' q (hni q hq)]
    · rw [fr.relabel_apply x' hadm]
      exact (hadm'.1 s).2.2.2.1.trans (hadm.1 s).2.2.2.1.symm
  · intro K hK I hI q hq _ h1 h2
    rw [hs] at hq
    rcases hq with hq | ⟨s, rfl⟩
    · rw [relabel_of_not x' q (hni q hq)]
    · rw [fr.relabel_apply x' hadm]
      exact hsplit K hK I hI s h1 h2

theorem split_iff_of_records {x x' : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (hadm' : fr.IsAdmissible x') {K : IntermediateField D.F D.L} (hK : K ∈ levelFields D m)
    (s : Position m) : IsSplitIn K (x' s) ↔ IsSplitIn K (x s) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hK
  have a := (hadm'.1 s).2.2.2.2 i
  have b := (hadm.1 s).2.2.2.2 i
  rw [hi] at a b
  exact a.trans b.symm

theorem charSample_of_regular (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {Ks : List (IntermediateField D.F D.L)}
    {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ}
    (hreg : Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w fr.H (fr.twistAt x)) :
    fr.twistAt x ∈ charSample D.p D.L (enlargedSet D) fr.H := by
  refine ⟨fun h => ?_, supportNorm_le_of_regularP ?_ hreg⟩
  · have e := fr.twistAt_selTau hsec hT hS hadm (posA m)
    rw [h] at e
    exact hadm.2.1 (posA m) (by simpa using e.symm)
  · rw [fr.supportSet_twistAt hsec hT hS hadm]
    exact (Finset.finite_toSet _).union (Set.finite_range _)

section

variable {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F}

theorem regular_level_top (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 fr.H (fr.twistAt t₁) := by
  have h0 : (fun _ : Position m => false) ≠ (fun _ => true) := fun e => by
    simpa using congrFun e (posA m)
  have hadm₀ := (hsat _ h0).1
  have hadm₁ := fr.admissible_top hm hsat
  exact fr.regular_transport hsec hT hS hadm₁ hadm₀
    (fun K hK _ _ s _ _ => fr.split_iff_of_records hadm₁ hadm₀ hK s) (hsat _ h0).2.2.2.2.2.1

theorem regular_low_top (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
      (regConst D).2 fr.H (fr.twistAt t₁) := by
  let i₀ : Fin (m - 2) := ⟨0, by omega⟩
  let ε₁ : Cube (Position m) := Function.update (fun _ => true) (.inl i₀) false
  have hε₁ : ε₁ ≠ fun _ => true := fun e => by simpa [ε₁] using congrFun e (.inl i₀)
  have hadm₁ := fr.admissible_top hm hsat
  have hadm' := (hsat ε₁ hε₁).1
  have hfirst := (hsat ε₁ hε₁).2.2.2.2.2.2.1
  have hb : 1 < Real.log (Real.log fr.H) :=
    one_lt_of_windows hm (lt_of_le_of_lt (hfirst.1 ⟨0, by omega⟩).1.2.2.1
      (hfirst.1 ⟨0, by omega⟩).1.2.2.2) (lt_of_le_of_lt hfirst.2.1.2.2.1.1 hfirst.2.1.2.2.1.2)
  refine fr.regular_transport hsec hT hS hadm₁ hadm' (fun K _ I hI s h1 h2 => ?_)
    (hsat ε₁ hε₁).2.2.2.2.1
  by_cases hs : s = .inl i₀
  · exfalso
    subst hs
    have hw := (hfirst.1 i₀).1.2.2
    have hcell : fr.positionCell (.inr (.inl i₀)) = cellOf fr.H (t₁ (.inl i₀)) :=
      (hadm₁.1 (.inl i₀)).2.2.2.1.symm
    change (window m (.inl i₀) (Real.log (Real.log fr.H))).1 ≤
        cellLevel fr.H (fr.positionCell (.inr (.inl i₀))) ∧
      cellLevel fr.H (fr.positionCell (.inr (.inl i₀))) <
        (window m (.inl i₀) (Real.log (Real.log fr.H))).2 at hw
    rw [hcell] at hw
    obtain ⟨h35, h45, -, -⟩ := window_inl_bounds hb i₀ hw
    have h8 := cellLevel_ge hb (cellOf_nonneg (hadm₁.1 (.inl i₀)).2.2.1)
    have hlow := not_mem_low_of_prefix hb h8 h35 h45
    simp only [lowIntervals, List.mem_cons, List.not_mem_nil, or_false]
      at hI
    rcases hI with rfl | rfl
    · exact hlow.1 ⟨h1, h2⟩
    · exact hlow.2 ⟨h1, h2⟩
  · have e : cubeCorner t₀ t₁ ε₁ s = t₁ s := by
      rw [cubeCorner_apply]
      simp [ε₁, hs]
    rw [e]

end

end Shape

end B0199.Moment.Cube
