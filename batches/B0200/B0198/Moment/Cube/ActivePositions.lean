module

public import B0198.Moment.Cube.StrictLabels
public import B0198.Moment.Cube.MonomialCoefficients
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open scoped Pointwise

section Characters

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem quadraticBit_selTau_of_odd (a : SquareClass F) (q : PrimeIdeal F)
    (hq : (2 : 𝓞 F) ∉ q.asIdeal) (ho : ¬ Even (ord q (Quotient.out a))) :
    quadraticBit L a (selTau L q) = 1 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hin, hmove⟩ := selTau_spec (L := L) q hq
  let I := (primeAbove L q).inertia Gal(L/F)
  let _ : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  let π : I →* ℤˣ := (quadraticCharacter L a).comp I.subtype
  have hπ : Continuous π :=
    ((isLocallyConstant_quadraticCharacter a).comp_continuous continuous_subtype_val).continuous
  have h2 : IsPGroup 2 ℤˣ := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; rfl)
  have hgen := (B0198.RamifiedCharacters.inertia_generator F L q (primeAbove L q) hq hP
    hl).2 ⟨selTau L q, hin⟩ hmove ℤˣ π hπ h2
  by_contra hne
  have h1 : quadraticCharacter L a (selTau L q) = 1 := by
    rcases zmod_two_cases (quadraticBit L a (selTau L q)) with h | h
    · exact (quadraticBit_eq_zero_iff a _).mp h
    · exact absurd h hne
  have hfix : ∀ g ∈ (primeAbove L q).inertia Gal(L/F),
      g (squareRoot L a) = squareRoot L a := by
    intro g hg
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨g, hg⟩)
    have hπg : π ⟨g, hg⟩ = 1 := by
      rw [← hn]
      change quadraticCharacter L a (selTau L q) ^ n = 1
      rw [h1, one_zpow]
    exact (quadraticCharacter_eq_one_iff a g).mp hπg
  have hd := B0198.RamifiedCharacters.inertia_divisibility F L q (primeAbove L q) hP hl 2
    two_pos (Quotient.out a) (squareRoot L a) (squareRoot_sq L a) hfix
  exact ho (even_iff_two_dvd.mpr (by exact_mod_cast hd))

theorem quadraticBit_selTau_eq_one_iff (a : SquareClass F) (q : PrimeIdeal F)
    (hq : (2 : 𝓞 F) ∉ q.asIdeal) :
    quadraticBit L a (selTau L q) = 1 ↔ ¬ Even (ord q (Quotient.out a)) := by
  refine ⟨fun h he => ?_, quadraticBit_selTau_of_odd a q hq⟩
  have h0 := quadraticCharacter_inertia_of_even (L := L) a q hq he (selTau_spec q hq).1
  rw [← quadraticBit_eq_zero_iff] at h0
  rw [h0] at h
  exact zero_ne_one h

theorem squareClass_eq_of_quadraticBit {a b : SquareClass F}
    (h : ∀ g, quadraticBit L a g = quadraticBit L b g) : a = b := by
  let : TopologicalSpace B0198.RamifiedCharacters.Binary := ⊥
  have : DiscreteTopology B0198.RamifiedCharacters.Binary := ⟨rfl⟩
  obtain ⟨e, he⟩ := B0198.RamifiedCharacters.quadratic_kummer F L two_ne_zero
  let χ : SquareClass F → B0198.RamifiedCharacters.QuadraticCharacter F L := fun c =>
    ⟨quadraticBit L c, (isLocallyConstant_quadraticBit c).continuous,
      fun g h => quadraticBit_mul c g h, fun g hg => absurd hg (Set.notMem_empty g)⟩
  have key : ∀ c, e (χ c) = c := by
    intro c
    have hc := (he (χ c) (Quotient.out c)).mpr ⟨squareRoot L c, squareRoot_sq L c, fun g => by
      change g (squareRoot L c) = squareRoot L c ↔ quadraticBit L c g = 0
      rw [quadraticBit_eq_zero_iff, quadraticCharacter_eq_one_iff]⟩
    rw [hc]
    exact QuotientGroup.out_eq' c
  rw [← key a, ← key b]
  exact congrArg e (Subtype.ext (funext h))

end Characters

variable {D : Datum}

theorem candidates_cell {k X : ℕ} {e : GridRecord D k} {p : PrimeIdeal D.F}
    (h : p ∈ candidates D k X e) : e.1 = cellOf X p :=
  h.2.2.1.symm

theorem candidates_record_eq {k X : ℕ} {e e' : GridRecord D k} {p : PrimeIdeal D.F}
    (h : p ∈ candidates D k X e) (h' : p ∈ candidates D k X e') : e = e' :=
  Prod.ext ((candidates_cell h).trans (candidates_cell h').symm)
    (funext fun m => Bool.eq_iff_iff.mpr ((h.2.2.2 m).symm.trans (h'.2.2.2 m)))

def PrimeLargeSplit (d : LowDatum D) (k X : ℕ) (p : PrimeIdeal D.F) : Prop :=
  Real.exp (bOf X ^ 8) < primeNorm p ∧ IsSplitIn (levelField d (k + 1)) p

def prefixInterval (k X : ℕ) (i : Fin k) : ℝ × ℝ :=
  let b := bOf X
  (b ^ (0.35 : ℝ) + i * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k,
    b ^ (0.35 : ℝ) + (i + 1) * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k)

def halfResidueOf (d : LowDatum D) (x : Residue D d.lattice 2) : Residue D d.lattice 1 :=
  Classical.epsilon fun s => ∃ y : Lat D d.lattice,
    x = toResidue D d.lattice 2 (2 • y) ∧ s = toResidue D d.lattice 1 y

def PrefixEligiblePrime (d : LowDatum D) (k X : ℕ) (θ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (i : Fin k) (p : PrimeIdeal D.F) : Prop :=
  PrimeLargeSplit d k X p ∧ θ (selTau D.L p) = 0 ∧
    (prefixInterval k X i).1 ≤ cellLevel X (cellOf X p) ∧
    cellLevel X (cellOf X p) ≤ (prefixInterval k X i).2

def EndpointEligiblePrimes (d : LowDatum D) (k X : ℕ)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) (p q : PrimeIdeal D.F) : Prop :=
  PrimeLargeSplit d k X p ∧ PrimeLargeSplit d k X q ∧
    bOf X ^ (0.72 : ℝ) ≤ cellLevel X (cellOf X p) ∧ cellLevel X (cellOf X p) ≤ bOf X ^ (0.76 : ℝ) ∧
    bOf X ^ (0.84 : ℝ) ≤ cellLevel X (cellOf X q) ∧ cellLevel X (cellOf X q) ≤ bOf X ^ (0.9 : ℝ) ∧
    betaResidue D d.lattice (halfResidueOf d (θ (selTau D.L p)))
      (halfResidueOf d (θ (selTau D.L q))) = 1

structure ChoiceFacts (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) (t : ActiveTuple k D.F)
    (I : Finset (PrimeIdeal D.F)) (c : SquareClass D.F) : Prop where
  prefix_eligible : ∀ i, PrefixEligiblePrime d k X θ i (t.1 i)
  prefix_minimal : ∀ i, ∀ p ∈ oddSupport (enlargedSet D) a, PrefixEligiblePrime d k X θ i p →
    cellOf X (t.1 i) ≤ cellOf X p
  endpoint_eligible : EndpointEligiblePrimes d k X θ t.2.1 t.2.2
  endpoint_minimal : ∀ p ∈ oddSupport (enlargedSet D) a, ∀ q ∈ oddSupport (enlargedSet D) a,
    EndpointEligiblePrimes d k X θ p q → cellOf X t.2.1 < cellOf X p ∨
      (cellOf X t.2.1 = cellOf X p ∧ cellOf X t.2.2 ≤ cellOf X q)
  mem_prefix : ∀ i, t.1 i ∈ oddSupport (enlargedSet D) a
  mem_first : t.2.1 ∈ oddSupport (enlargedSet D) a
  mem_second : t.2.2 ∈ oddSupport (enlargedSet D) a
  mem_inactive : ∀ p, p ∈ I ↔ p ∈ oddSupport (enlargedSet D) a ∧ (∀ i, t.1 i ≠ p) ∧
    t.2.1 ≠ p ∧ t.2.2 ≠ p
  bits : ∀ g, quadraticBit D.L a g = quadraticBit D.L c g +
    ∑ i, sectionScalar d (t.1 i) 1 g + sectionScalar d t.2.1 1 g + sectionScalar d t.2.2 1 g

namespace CubeFrame

variable (fr : CubeFrame D)

theorem recordSplits_iff {e : GridRecord D fr.k} {p : PrimeIdeal D.F}
    (h : p ∈ candidates D fr.k fr.X e) :
    fr.RecordSplits e ↔ IsSplitIn (levelField fr.d (fr.k + 1)) p := by
  constructor
  · rintro ⟨m, hm, he⟩
    have h1 : ∀ g ∈ decomposition D.L (.inl p),
        g ∈ ((levelFields D (fr.k + 1)).get m).fixingSubgroup := (h.2.2.2 m).mpr he
    rw [hm] at h1
    exact h1
  · intro hs
    obtain ⟨m, hm⟩ := List.mem_iff_get.mp (show levelField fr.d (fr.k + 1) ∈
      levelFields D (fr.k + 1) from List.mem_map.mpr
        ⟨fr.d, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    refine ⟨m, hm, (h.2.2.2 m).mp ?_⟩
    show ∀ g ∈ decomposition D.L (.inl p), g ∈ ((levelFields D (fr.k + 1)).get m).fixingSubgroup
    rw [hm]
    exact hs

theorem inactive_not_mem {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    {p : PrimeIdeal D.F} (hp : p ∈ fr.inactive) : p ∉ enlargedSet D := by
  have h : p ∈ oddSupport (enlargedSet D) fr.base := by
    rw [ht.2.2.2.2]
    exact Finset.mem_coe.mpr hp
  exact h.1

theorem primeAt_not_mem {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) :
    ∀ P, fr.primeAt t P ∉ enlargedSet D
  | .inl p => fr.inactive_not_mem ht p.2
  | .inr (.inl i) => (ht.1 i).1
  | .inr (.inr false) => ht.2.1.1
  | .inr (.inr true) => ht.2.2.1.1

theorem positionLargeSplit_iff {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) :
    ∀ P, fr.PositionLargeSplit P ↔ PrimeLargeSplit fr.d fr.k fr.X (fr.primeAt t P)
  | .inl _ => Iff.rfl
  | .inr (.inl i) => by
    show fr.RecordSplits (fr.prefixRecords i) ↔ _
    rw [fr.recordSplits_iff (ht.1 i)]
    exact ⟨fun h => ⟨(ht.1 i).2.1, h⟩, fun h => h.2⟩
  | .inr (.inr false) => by
    show fr.RecordSplits fr.recordA ↔ _
    rw [fr.recordSplits_iff ht.2.1]
    exact ⟨fun h => ⟨ht.2.1.2.1, h⟩, fun h => h.2⟩
  | .inr (.inr true) => by
    show fr.RecordSplits fr.recordB ↔ _
    rw [fr.recordSplits_iff ht.2.2.1]
    exact ⟨fun h => ⟨ht.2.2.1.2.1, h⟩, fun h => h.2⟩

theorem positionCell_eq {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) :
    ∀ P, fr.positionCell P = cellOf fr.X (fr.primeAt t P)
  | .inl _ => rfl
  | .inr (.inl i) => candidates_cell (ht.1 i)
  | .inr (.inr false) => candidates_cell ht.2.1
  | .inr (.inr true) => candidates_cell ht.2.2.1

theorem positionLabel_eq (hS : IsEnlargedSet D (enlargedSet D)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2) :
    ∀ P, fr.positionLabel (fr.strictLabel 2 t θ) P = θ (selTau D.L (fr.primeAt t P))
  | .inl p => by
    have hp := fr.inactive_not_mem ht p.2
    have hd : selTau D.L p.1 ∈ decomposition D.L (.inl p.1) := Ideal.inertia_le_stabilizer _
      (selTau_spec (L := D.L) p.1 (odd_of_not_mem_enlargedSet hS hp)).1
    simp only [CubeFrame.positionLabel]
    rw [dite_eq_left hd]
    simp only [CubeFrame.strictLabel]
    exact ite_eq_left (Or.inr ⟨p.1, p.2, rfl⟩)
  | .inr (.inl _) => rfl
  | .inr (.inr false) => rfl
  | .inr (.inr true) => rfl

theorem prefixEligible_iff (hS : IsEnlargedSet D (enlargedSet D)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2) (i : Fin fr.k)
    (P : Position fr) : fr.PrefixEligible (fr.strictLabel 2 t θ) i P ↔
      PrefixEligiblePrime fr.d fr.k fr.X θ i (fr.primeAt t P) := by
  unfold CubeFrame.PrefixEligible
  rw [fr.positionLargeSplit_iff ht P, fr.positionLabel_eq hS ht θ P, fr.positionCell_eq ht P]
  rfl

theorem endpointEligible_iff (hS : IsEnlargedSet D (enlargedSet D))
    {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2) (P Q : Position fr) :
    fr.EndpointEligible (fr.strictLabel 2 t θ) P Q ↔
      EndpointEligiblePrimes fr.d fr.k fr.X θ (fr.primeAt t P) (fr.primeAt t Q) := by
  simp only [CubeFrame.EndpointEligible]
  rw [fr.positionLargeSplit_iff ht P, fr.positionLargeSplit_iff ht Q,
    fr.positionLabel_eq hS ht θ P, fr.positionLabel_eq hS ht θ Q, fr.positionCell_eq ht P,
    fr.positionCell_eq ht Q]
  rfl

theorem sectionScalar_selTau_self (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) : sectionScalar fr.d p 1 (selTau D.L p) = 1 :=
  (sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).2.2.1

theorem sectionScalar_selTau_ne (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p r : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hr : r ∉ enlargedSet D) (h : r ≠ p) :
    sectionScalar fr.d r 1 (selTau D.L p) = 0 :=
  (sectionScalar_spec fr.d hsec r (odd_of_not_mem_enlargedSet hS hr) hr).2.2.2 p hp
    (Ne.symm h) _ (selTau_spec (L := D.L) p (odd_of_not_mem_enlargedSet hS hp)).1

theorem quadraticBit_base_of_mem (hS : IsEnlargedSet D (enlargedSet D))
    {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) {p : PrimeIdeal D.F}
    (h : p ∈ fr.inactive) : quadraticBit D.L fr.base (selTau D.L p) = 1 := by
  have hm : p ∈ oddSupport (enlargedSet D) fr.base := by
    rw [ht.2.2.2.2]
    exact Finset.mem_coe.mpr h
  exact quadraticBit_selTau_of_odd _ _ (odd_of_not_mem_enlargedSet hS hm.1) hm.2

theorem quadraticBit_base_of_not_mem (hS : IsEnlargedSet D (enlargedSet D))
    {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (h : p ∉ fr.inactive) :
    quadraticBit D.L fr.base (selTau D.L p) = 0 := by
  have hp2 := odd_of_not_mem_enlargedSet hS hp
  rw [quadraticBit_eq_zero_iff]
  refine quadraticCharacter_inertia_of_even _ p hp2 ?_ (selTau_spec (L := D.L) p hp2).1
  by_contra hodd
  have hm : p ∈ oddSupport (enlargedSet D) fr.base := ⟨hp, hodd⟩
  rw [ht.2.2.2.2] at hm
  exact h (Finset.mem_coe.mp hm)

theorem quadraticBit_twistAt_primeAt (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (P : Position fr) :
    quadraticBit D.L (fr.twistAt t) (selTau D.L (fr.primeAt t P)) = 1 := by
  have hne : ∀ P', fr.primeAt t P' = fr.primeAt t P → P' = P := fun P' e => ht.2.2.2.1 e
  have hpre : ∀ i, t.1 i ∉ enlargedSet D := fun i => (ht.1 i).1
  have hA := ht.2.1.1
  have hB := ht.2.2.1.1
  rcases P with ⟨q, hq⟩ | i | b
  · have hp := fr.inactive_not_mem ht hq
    show quadraticBit D.L (fr.twistAt t) (selTau D.L q) = 1
    rw [fr.twistAt_spec hS hsec t ht, fr.quadraticBit_base_of_mem hS ht hq,
      Finset.sum_eq_zero fun i _ => fr.sectionScalar_selTau_ne hS hsec hp (hpre i)
        fun e => absurd (hne (.inr (.inl i)) e) (by simp),
      fr.sectionScalar_selTau_ne hS hsec hp hA fun e => absurd (hne (.inr (.inr false)) e)
        (by simp),
      fr.sectionScalar_selTau_ne hS hsec hp hB fun e => absurd (hne (.inr (.inr true)) e)
        (by simp)]
    simp
  · have hp := hpre i
    show quadraticBit D.L (fr.twistAt t) (selTau D.L (t.1 i)) = 1
    rw [fr.twistAt_spec hS hsec t ht, fr.quadraticBit_base_of_not_mem hS ht hp
        fun h => absurd (hne (.inl ⟨t.1 i, h⟩) rfl) (by simp),
      Finset.sum_eq_single i (fun j _ hj => fr.sectionScalar_selTau_ne hS hsec hp (hpre j)
        fun e => hj (by simpa using hne (.inr (.inl j)) e))
        (fun h => absurd (Finset.mem_univ i) h),
      fr.sectionScalar_selTau_self hS hsec hp,
      fr.sectionScalar_selTau_ne hS hsec hp hA fun e => absurd (hne (.inr (.inr false)) e)
        (by simp),
      fr.sectionScalar_selTau_ne hS hsec hp hB fun e => absurd (hne (.inr (.inr true)) e)
        (by simp)]
    simp
  · cases b
    · show quadraticBit D.L (fr.twistAt t) (selTau D.L t.2.1) = 1
      rw [fr.twistAt_spec hS hsec t ht, fr.quadraticBit_base_of_not_mem hS ht hA
          fun h => absurd (hne (.inl ⟨t.2.1, h⟩) rfl) (by simp),
        Finset.sum_eq_zero fun i _ => fr.sectionScalar_selTau_ne hS hsec hA (hpre i)
          fun e => absurd (hne (.inr (.inl i)) e) (by simp),
        fr.sectionScalar_selTau_self hS hsec hA,
        fr.sectionScalar_selTau_ne hS hsec hA hB fun e => absurd (hne (.inr (.inr true)) e)
          (by simp)]
      simp
    · show quadraticBit D.L (fr.twistAt t) (selTau D.L t.2.2) = 1
      rw [fr.twistAt_spec hS hsec t ht, fr.quadraticBit_base_of_not_mem hS ht hB
          fun h => absurd (hne (.inl ⟨t.2.2, h⟩) rfl) (by simp),
        Finset.sum_eq_zero fun i _ => fr.sectionScalar_selTau_ne hS hsec hB (hpre i)
          fun e => absurd (hne (.inr (.inl i)) e) (by simp),
        fr.sectionScalar_selTau_ne hS hsec hB hA fun e => absurd (hne (.inr (.inr false)) e)
          (by simp),
        fr.sectionScalar_selTau_self hS hsec hB]
      simp

theorem quadraticBit_twistAt_of_forall_ne (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    (hex : ∀ P, fr.primeAt t P ≠ p) : quadraticBit D.L (fr.twistAt t) (selTau D.L p) = 0 := by
  rw [fr.twistAt_spec hS hsec t ht,
    fr.quadraticBit_base_of_not_mem hS ht hp fun h => hex (.inl ⟨p, h⟩) rfl,
    Finset.sum_eq_zero fun i _ => fr.sectionScalar_selTau_ne (r := t.1 i) hS hsec hp (ht.1 i).1
      (hex (.inr (.inl i))),
    fr.sectionScalar_selTau_ne (r := t.2.1) hS hsec hp ht.2.1.1 (hex (.inr (.inr false))),
    fr.sectionScalar_selTau_ne (r := t.2.2) hS hsec hp ht.2.2.1.1 (hex (.inr (.inr true)))]
  simp

theorem mem_oddSupport_twistAt (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (p : PrimeIdeal D.F) :
    p ∈ oddSupport (enlargedSet D) (fr.twistAt t) ↔ ∃ P, fr.primeAt t P = p := by
  constructor
  · rintro ⟨hp, hodd⟩
    have h := (quadraticBit_selTau_eq_one_iff (L := D.L) _ p
      (odd_of_not_mem_enlargedSet hS hp)).mpr hodd
    by_contra hn
    rw [fr.quadraticBit_twistAt_of_forall_ne hS hsec ht hp fun P e => hn ⟨P, e⟩] at h
    exact zero_ne_one h
  · rintro ⟨P, rfl⟩
    have hp := fr.primeAt_not_mem ht P
    exact ⟨hp, (quadraticBit_selTau_eq_one_iff (L := D.L) _ _
      (odd_of_not_mem_enlargedSet hS hp)).mp (fr.quadraticBit_twistAt_primeAt hS hsec ht P)⟩

theorem choiceFacts (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {a : SquareClass D.F} (ha : fr.twistAt t = a)
    (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2)
    (hf : fr.IsFirstEligible (fr.strictLabel 2 t θ)) :
    ChoiceFacts fr.d fr.k fr.X a θ t fr.inactive fr.base := by
  subst ha
  have hos := fr.mem_oddSupport_twistAt hS hsec ht
  have hne : ∀ P P', fr.primeAt t P' = fr.primeAt t P → P' = P := fun P P' e => ht.2.2.2.1 e
  obtain ⟨hpre, hend, hmin⟩ := hf
  refine ⟨fun i => (fr.prefixEligible_iff hS ht θ i _).mp (hpre i).1, ?_, ?_, ?_,
    fun i => (hos _).mpr ⟨.inr (.inl i), rfl⟩, (hos _).mpr ⟨.inr (.inr false), rfl⟩,
    (hos _).mpr ⟨.inr (.inr true), rfl⟩, ?_, fr.twistAt_spec hS hsec t ht⟩
  · intro i p hp hE
    obtain ⟨P, rfl⟩ := (hos p).mp hp
    have h := (hpre i).2 P ((fr.prefixEligible_iff hS ht θ i P).mpr hE)
    rwa [fr.positionCell_eq ht P, candidates_cell (ht.1 i)] at h
  · exact (fr.endpointEligible_iff hS ht θ _ _).mp hend
  · intro p hp q hq hE
    obtain ⟨P, rfl⟩ := (hos p).mp hp
    obtain ⟨Q, rfl⟩ := (hos q).mp hq
    have h := hmin P Q ((fr.endpointEligible_iff hS ht θ P Q).mpr hE)
    rwa [fr.positionCell_eq ht P, fr.positionCell_eq ht Q, candidates_cell ht.2.1,
      candidates_cell ht.2.2.1] at h
  · intro p
    constructor
    · intro h
      refine ⟨(hos p).mpr ⟨.inl ⟨p, h⟩, rfl⟩, fun i e =>
        absurd (hne (.inl ⟨p, h⟩) (.inr (.inl i)) e) (by simp),
        fun e => absurd (hne (.inl ⟨p, h⟩) (.inr (.inr false)) e) (by simp),
        fun e => absurd (hne (.inl ⟨p, h⟩) (.inr (.inr true)) e) (by simp)⟩
    · rintro ⟨hp, h0, hA, hB⟩
      obtain ⟨P, hP⟩ := (hos p).mp hp
      rcases P with ⟨q, hq⟩ | i | b
      · rw [← hP]
        exact hq
      · exact absurd hP (h0 i)
      · cases b
        · exact absurd hP hA
        · exact absurd hP hB

end CubeFrame

theorem activePositionUniqueness_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    ActivePositionUniqueness := by
  intro D d k X a hcell θ q q' hq hq'
  obtain ⟨⟨d₁, k₁, X₁, pr₁, rA₁, rB₁, in₁, b₁⟩, t₁⟩ := q
  obtain ⟨⟨d₂, k₂, X₂, pr₂, rA₂, rB₂, in₂, b₂⟩, t₂⟩ := q'
  dsimp only at hq hq'
  obtain ⟨h₁, hk₁, hX₁, ht₁, ha₁, hf₁⟩ := hq
  obtain ⟨h₂, hk₂, hX₂, ht₂, ha₂, hf₂⟩ := hq'
  cases h₁
  cases hk₁
  cases hX₁
  have h₂' := h₂.symm
  have hk₂' := hk₂.symm
  have hX₂' := hX₂.symm
  cases h₂'
  cases hk₂'
  cases hX₂'
  have F₁ := CubeFrame.choiceFacts _ (hS D) (hsec D _) ht₁ ha₁ θ hf₁
  have F₂ := CubeFrame.choiceFacts _ (hS D) (hsec D _) ht₂ ha₂ θ hf₂
  dsimp only at F₁ F₂ ht₁ ht₂
  have hpre : ∀ i, t₁.1 i = t₂.1 i := fun i => hcell _ ⟨F₁.mem_prefix i,
    (F₁.prefix_eligible i).1.1⟩ _ ⟨F₂.mem_prefix i, (F₂.prefix_eligible i).1.1⟩
    (le_antisymm (F₁.prefix_minimal i _ (F₂.mem_prefix i) (F₂.prefix_eligible i))
      (F₂.prefix_minimal i _ (F₁.mem_prefix i) (F₁.prefix_eligible i)))
  have e₁ := F₁.endpoint_minimal _ F₂.mem_first _ F₂.mem_second F₂.endpoint_eligible
  have e₂ := F₂.endpoint_minimal _ F₁.mem_first _ F₁.mem_second F₁.endpoint_eligible
  have hcA := le_antisymm (e₁.elim le_of_lt fun h => h.1.le) (e₂.elim le_of_lt fun h => h.1.le)
  have hcB := le_antisymm
    (e₁.elim (fun h => absurd h (by rw [hcA]; exact lt_irrefl _)) And.right)
    (e₂.elim (fun h => absurd h (by rw [hcA]; exact lt_irrefl _)) And.right)
  have hA : t₁.2.1 = t₂.2.1 := hcell _ ⟨F₁.mem_first, F₁.endpoint_eligible.1.1⟩ _
    ⟨F₂.mem_first, F₂.endpoint_eligible.1.1⟩ hcA
  have hB : t₁.2.2 = t₂.2.2 := hcell _ ⟨F₁.mem_second, F₁.endpoint_eligible.2.1.1⟩ _
    ⟨F₂.mem_second, F₂.endpoint_eligible.2.1.1⟩ hcB
  have ht : t₁ = t₂ := Prod.ext (funext hpre) (Prod.ext hA hB)
  subst ht
  have hpr : pr₁ = pr₂ := funext fun i => candidates_record_eq (ht₁.1 i) (ht₂.1 i)
  have hrA : rA₁ = rA₂ := candidates_record_eq ht₁.2.1 ht₂.2.1
  have hrB : rB₁ = rB₂ := candidates_record_eq ht₁.2.2.1 ht₂.2.2.1
  have hin : in₁ = in₂ := Finset.ext fun p => (F₁.mem_inactive p).trans (F₂.mem_inactive p).symm
  have hb : b₁ = b₂ := squareClass_eq_of_quadraticBit (L := D.L) fun g => by
    have h := (F₁.bits g).symm.trans (F₂.bits g)
    exact add_right_cancel (add_right_cancel (add_right_cancel h))
  subst hpr hrA hrB hin hb
  rfl

end B0198.Moment.Cube
