module

public import B0198.Moment.Means.LabelSums
public import B0198.Moment.Cube.Conditions
public import B0198.RamifiedCharacters.Core.LiftCounts

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset

variable {D : Datum}

theorem isFull_reduce_iff (hS : D.S ⊆ enlargedSet D) {d : LowDatum D} {X : ℕ}
    {a : SquareClass D.F} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    (hcol : ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) :
    IsFull d 3 X a c ↔ IsFull d 2 X a (fun g => residueMap D d.lattice 3 2 (c g)) := by
  have hlabel : ∀ p ∈ largePrimes D X a,
      inertiaLabel d 2 (fun g => residueMap D d.lattice 3 2 (c g)) p = inertiaLabel d 3 c p := by
    intro p hp
    obtain ⟨hpS, odd, hodd⟩ := largePrime_conditions hS hp
    exact inertiaLabel_reduce (by rw [hcol]; exact column_selTau d a hpS odd hodd)
  unfold IsFull
  have e : {m : Residue D d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D X a, ∃ g : Gal(D.L/D.F),
      m = (residueAction D d.lattice 1 g (inertiaLabel d 3 c p) + d.column g, 1)} =
      {m | ∃ p ∈ largePrimes D X a, ∃ g : Gal(D.L/D.F), m = (residueAction D d.lattice 1 g
        (inertiaLabel d 2 (fun g => residueMap D d.lattice 3 2 (c g)) p) + d.column g, 1)} := by
    ext m
    constructor
    · rintro ⟨p, hp, g, e⟩
      exact ⟨p, hp, g, by rw [e, hlabel p hp]⟩
    · rintro ⟨p, hp, g, e⟩
      exact ⟨p, hp, g, by rw [e, hlabel p hp]⟩
  rw [e]

section Specifications

variable (fr : CubeFrame D)

def tableOf (t : ActiveTuple fr.k D.F) : Position fr → Position fr → TableEntry fr :=
  fun P Q => fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q)

def reduceThree (c : Gal(D.L/D.F) → Residue D fr.d.lattice 3) :
    Gal(D.L/D.F) → Residue D fr.d.lattice 2 :=
  fun g => residueMap D fr.d.lattice 3 2 (c g)

open scoped Classical in
def fullThree (t : ActiveTuple fr.k D.F) : Finset (Gal(D.L/D.F) → Residue D fr.d.lattice 3) :=
  (representatives_finite fr.d 3 (fr.twistAt t)).toFinset.filter fun c =>
    reduceThree fr c ∈ representatives fr.d 2 (fr.twistAt t) ∧
      (∀ g, residueMap D fr.d.lattice 2 1 (reduceThree fr c g) = fr.d.column g) ∧
      IsFull fr.d 2 fr.X (fr.twistAt t) (reduceThree fr c)

open scoped Classical in
def liftLabels (t : ActiveTuple fr.k D.F) (c : Gal(D.L/D.F) → Residue D fr.d.lattice 3) :
    Finset (fr.StrictLabel (fr.k + 1)) :=
  ((representatives_finite fr.d (fr.k + 1) (fr.twistAt t)).toFinset.filter fun θ =>
    ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (θ g) = c g).image (fr.strictLabel (fr.k + 1) t)

theorem mem_liftLabels (t : ActiveTuple fr.k D.F) (c : Gal(D.L/D.F) → Residue D fr.d.lattice 3)
    (ℓ : fr.StrictLabel (fr.k + 1)) :
    ℓ ∈ liftLabels fr t c ↔ ∃ θ ∈ representatives fr.d (fr.k + 1) (fr.twistAt t),
      fr.strictLabel (fr.k + 1) t θ = ℓ ∧
        ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (θ g) = c g := by
  classical
  unfold liftLabels
  simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨θ, ⟨hθ, hred⟩, rfl⟩
    exact ⟨θ, hθ, rfl, hred⟩
  · rintro ⟨θ, hθ, rfl, hred⟩
    exact ⟨θ, ⟨hθ, hred⟩, rfl⟩

theorem satisfiesFixed_iff (t : ActiveTuple fr.k D.F) (ht : fr.IsAdmissible t)
    (ℓ₂ : fr.StrictLabel 2) (ℓ₃ : fr.StrictLabel 3) (l : List (fr.StrictLabel (fr.k + 1))) :
    fr.SatisfiesFixed ⟨tableOf fr t, ℓ₂, ℓ₃, l⟩ t ↔ ∃ c ∈ fullThree fr t,
      fr.strictLabel 2 t (reduceThree fr c) = ℓ₂ ∧ fr.strictLabel 3 t c = ℓ₃ ∧
        ∀ x ∈ l, x ∈ liftLabels fr t c := by
  classical
  constructor
  · rintro ⟨-, -, c₂, hc₂, hl₂, hcol, hfull, c₃, hc₃, hl₃, hred, hlifts⟩
    have e : reduceThree fr c₃ = c₂ := funext hred
    refine ⟨c₃, ?_, by rw [e]; exact hl₂, hl₃, fun x hx => ?_⟩
    · simp only [fullThree, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hc₃, by rw [e]; exact hc₂, by rw [e]; exact hcol, by rw [e]; exact hfull⟩
    · obtain ⟨θ, hθ, hlθ, hredθ⟩ := hlifts x hx
      exact (mem_liftLabels fr t c₃ x).mpr ⟨θ, hθ, hlθ, hredθ⟩
  · rintro ⟨c, hc, hl₂, hl₃, hlifts⟩
    simp only [fullThree, Finset.mem_filter, Set.Finite.mem_toFinset] at hc
    obtain ⟨hc₃, hc₂, hcol, hfull⟩ := hc
    refine ⟨ht, fun P Q => rfl, reduceThree fr c, hc₂, hl₂, hcol, hfull, c, hc₃, hl₃,
      fun g => rfl, fun x hx => ?_⟩
    obtain ⟨θ, hθ, hlθ, hredθ⟩ := (mem_liftLabels fr t c x).mp (hlifts x hx)
    exact ⟨θ, hθ, hlθ, hredθ⟩

theorem liftLabels_card (hlift : LiftLabelCount) (t : ActiveTuple fr.k D.F)
    (ht : fr.IsAdmissible t) {c : Gal(D.L/D.F) → Residue D fr.d.lattice 3}
    (hc : c ∈ representatives fr.d 3 (fr.twistAt t)) :
    (liftLabels fr t c).card = 0 ∨ ∃ e : ℕ, (liftLabels fr t c).card = 2 ^ e := by
  have h := hlift D fr t ht c hc
  have e : (liftLabels fr t c : Set (fr.StrictLabel (fr.k + 1))) =
      {ℓ | ∃ θ ∈ representatives fr.d (fr.k + 1) (fr.twistAt t),
        (∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (θ g) = c g) ∧
          fr.strictLabel (fr.k + 1) t θ = ℓ} := by
    ext ℓ
    rw [Finset.mem_coe, mem_liftLabels fr]
    constructor
    · rintro ⟨θ, hθ, h1, h2⟩
      exact ⟨θ, hθ, h2, h1⟩
    · rintro ⟨θ, hθ, h2, h1⟩
      exact ⟨θ, hθ, h1, h2⟩
  have hcard : (liftLabels fr t c).card =
      Set.ncard (↑(liftLabels fr t c) : Set (fr.StrictLabel (fr.k + 1))) :=
    (Set.ncard_coe_finset _).symm
  rw [hcard, e]
  exact h.2

theorem nonempty_liftLabels_iff (t : ActiveTuple fr.k D.F)
    (c : Gal(D.L/D.F) → Residue D fr.d.lattice 3) :
    (liftLabels fr t c).Nonempty ↔ HasLift fr.d 3 (fr.k + 1) (fr.twistAt t) c := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨θ, hθ, -, hred⟩ := (mem_liftLabels fr t c ℓ).mp hℓ
    exact ⟨θ, hθ, hred⟩
  · rintro ⟨θ, hθ, hred⟩
    exact ⟨_, (mem_liftLabels fr t c _).mpr ⟨θ, hθ, rfl, hred⟩⟩

open scoped Classical in
theorem specification_sum_eq (hinj : StrictLabelInjective) (hlift : LiftLabelCount)
    (t : ActiveTuple fr.k D.F) (ht : fr.IsAdmissible t) (Cols : Finset (fr.StrictLabel 2))
    (Labs : Finset (fr.StrictLabel 3)) (Lifts : Finset (fr.StrictLabel (fr.k + 1))) (m : ℕ)
    (hsub : ∀ c ∈ fullThree fr t, liftLabels fr t c ⊆ Lifts)
    (hbound : ∀ c ∈ fullThree fr t, (liftLabels fr t c).card ≤ 2 ^ m)
    (f : fr.StrictLabel 3 → ℂ) :
    ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs, ∑ s ∈ (range (m + 1)).powerset.erase ∅,
      ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
        expansionCoefficient s *
          (if fr.SatisfiesFixed ⟨tableOf fr t, ℓ₂, ℓ₃, List.ofFn ℓ⟩ t then f ℓ₃ else 0) =
    ∑ c ∈ (fullThree fr t).filter (fun c => fr.strictLabel 2 t (reduceThree fr c) ∈ Cols ∧
        fr.strictLabel 3 t c ∈ Labs),
      (if HasLift fr.d 3 (fr.k + 1) (fr.twistAt t) c then f (fr.strictLabel 3 t c) else 0) := by
  have hmem3 : ∀ c ∈ fullThree fr t, c ∈ representatives fr.d 3 (fr.twistAt t) := by
    intro c hc
    simp only [fullThree, Finset.mem_filter, Set.Finite.mem_toFinset] at hc
    exact hc.1
  have hcard : ∀ c ∈ fullThree fr t,
      (liftLabels fr t c).card = 0 ∨ ∃ e ≤ m, (liftLabels fr t c).card = 2 ^ e := by
    intro c hc
    rcases liftLabels_card fr hlift t ht (hmem3 c hc) with h | ⟨e, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨e, ?_, he⟩
      have := hbound c hc
      rw [he] at this
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hinj3 : Set.InjOn (fr.strictLabel 3 t) (fullThree fr t : Set _) := by
    intro c hc c' hc' e
    exact hinj D fr t 3 (by norm_num) ht c (hmem3 c hc) c' (hmem3 c' hc') e
  rw [label_sum_eq (fullThree fr t) (fun c => fr.strictLabel 2 t (reduceThree fr c))
    (fr.strictLabel 3 t) (liftLabels fr t) hinj3 Cols Labs Lifts m hsub hcard f
    (fun ℓ₂ ℓ₃ l => fr.SatisfiesFixed ⟨tableOf fr t, ℓ₂, ℓ₃, l⟩ t)
    (fun ℓ₂ ℓ₃ l => satisfiesFixed_iff fr t ht ℓ₂ ℓ₃ l)]
  refine Finset.sum_congr ?_ fun c _ => ?_
  · ext c
    simp only [Finset.mem_filter]
  · by_cases h : HasLift fr.d 3 (fr.k + 1) (fr.twistAt t) c
    · have h' := (nonempty_liftLabels_iff fr t c).mpr h
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ (liftLabels fr t c).Nonempty := fun h' =>
        h ((nonempty_liftLabels_iff fr t c).mp h')
      rw [ite_eq_right h', ite_eq_right h]

end Specifications

end B0198.Moment.Means
