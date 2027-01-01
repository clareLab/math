module

public import B0198.Moment.Cube.ActivePositions

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open scoped Pointwise

theorem quadraticCharacter_eq_of_quadraticBit {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {a b : SquareClass F} {g : Gal(L/F)}
    (h : quadraticBit L a g = quadraticBit L b g) :
    quadraticCharacter L a g = quadraticCharacter L b g := by
  have key : quadraticCharacter L a g = 1 ↔ quadraticCharacter L b g = 1 := by
    rw [← quadraticBit_eq_zero_iff, ← quadraticBit_eq_zero_iff, h]
  rcases Int.units_eq_one_or (quadraticCharacter L a g) with ha | ha <;>
    rcases Int.units_eq_one_or (quadraticCharacter L b g) with hb | hb
  · rw [ha, hb]
  · exact absurd (key.mp ha) (by rw [hb]; decide)
  · exact absurd (key.mpr hb) (by rw [ha]; decide)
  · rw [ha, hb]

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

theorem sectionScalar_eq_of_table {t t' : ActiveTuple fr.k D.F}
    (htab : ∀ P Q, fr.lowTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.lowTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (P Q : Position fr) (v : Place D.F) (hv : IsOld (enlargedSet D) v ∨ v = .inl (fr.primeAt t Q))
    (hv' : IsOld (enlargedSet D) v ∨ v = .inl (fr.primeAt t' Q)) (g : decomposition D.L v) :
    sectionScalar fr.d (fr.primeAt t P) 1 g.1 = sectionScalar fr.d (fr.primeAt t' P) 1 g.1 := by
  have h := congrFun (congrFun (congrArg TableEntry.localScalar (htab P Q)) v) g
  simp only [CubeFrame.lowTable, hv, hv', ↓reduceIte] at h
  exact h

theorem localAllowed_eq_of_table (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.lowTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.lowTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (m : ℕ) (v : Place D.F) (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) :
    localAllowed fr.d m (fr.twistAt t) v = localAllowed fr.d m (fr.twistAt t') v := by
  have hs : ∀ P (g : decomposition D.L v),
      sectionScalar fr.d (fr.primeAt t P) 1 g.1 = sectionScalar fr.d (fr.primeAt t' P) 1 g.1 := by
    intro P g
    rcases hv with ho | ⟨p, hp, rfl⟩
    · exact fr.sectionScalar_eq_of_table htab P (.inr (.inr false)) v (Or.inl ho) (Or.inl ho) g
    · exact fr.sectionScalar_eq_of_table htab P (.inl ⟨p, hp⟩) _ (Or.inr rfl) (Or.inr rfl) g
  have hψ : (quadraticCharacter D.L (fr.twistAt t)).comp (decomposition D.L v).subtype =
      (quadraticCharacter D.L (fr.twistAt t')).comp (decomposition D.L v).subtype := by
    refine MonoidHom.ext fun g => quadraticCharacter_eq_of_quadraticBit ?_
    have h0 : ∀ i, sectionScalar fr.d (t.1 i) 1 g.1 = sectionScalar fr.d (t'.1 i) 1 g.1 :=
      fun i => hs (.inr (.inl i)) g
    have hA : sectionScalar fr.d t.2.1 1 g.1 = sectionScalar fr.d t'.2.1 1 g.1 :=
      hs (.inr (.inr false)) g
    have hB : sectionScalar fr.d t.2.2 1 g.1 = sectionScalar fr.d t'.2.2 1 g.1 :=
      hs (.inr (.inr true)) g
    change quadraticBit D.L (fr.twistAt t) g.1 = quadraticBit D.L (fr.twistAt t') g.1
    rw [fr.twistAt_spec hS hsec t ht, fr.twistAt_spec hS hsec t' ht',
      Finset.sum_congr rfl fun i _ => h0 i, hA, hB]
  unfold localAllowed
  rw [hψ]

theorem isFull_iff_of_label (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    {θ θ' : Gal(D.L/D.F) → Residue D fr.d.lattice 2}
    (hl : fr.strictLabel 2 t θ = fr.strictLabel 2 t' θ') :
    IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔ IsFull fr.d 2 fr.X (fr.twistAt t') θ' := by
  have hval : ∀ P, θ (selTau D.L (fr.primeAt t P)) = θ' (selTau D.L (fr.primeAt t' P)) := by
    intro P
    rw [← fr.positionLabel_eq hS ht θ P, ← fr.positionLabel_eq hS ht' θ' P, hl]
  have hlab : ∀ P, inertiaLabel fr.d 2 θ (fr.primeAt t P) =
      inertiaLabel fr.d 2 θ' (fr.primeAt t' P) := by
    intro P
    unfold inertiaLabel
    rw [hval P]
  have hlarge : ∀ P, Real.exp (bOf fr.X ^ 8) < primeNorm (fr.primeAt t P) ↔
      Real.exp (bOf fr.X ^ 8) < primeNorm (fr.primeAt t' P) := by
    rintro (p | i | b)
    · exact Iff.rfl
    · exact ⟨fun _ => (ht'.1 i).2.1, fun _ => (ht.1 i).2.1⟩
    · cases b
      · exact ⟨fun _ => ht'.2.1.2.1, fun _ => ht.2.1.2.1⟩
      · exact ⟨fun _ => ht'.2.2.1.2.1, fun _ => ht.2.2.1.2.1⟩
  have hset : {m : Residue D fr.d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D fr.X (fr.twistAt t),
      ∃ g : Gal(D.L/D.F), m = (residueAction D fr.d.lattice 1 g (inertiaLabel fr.d 2 θ p) +
        fr.d.column g, 1)} =
      {m : Residue D fr.d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D fr.X (fr.twistAt t'),
      ∃ g : Gal(D.L/D.F), m = (residueAction D fr.d.lattice 1 g (inertiaLabel fr.d 2 θ' p) +
        fr.d.column g, 1)} := by
    ext m
    constructor
    · rintro ⟨p, ⟨hpo, hpl⟩, g, rfl⟩
      obtain ⟨P, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht p).mp hpo
      exact ⟨fr.primeAt t' P, ⟨(fr.mem_oddSupport_twistAt hS hsec ht' _).mpr ⟨P, rfl⟩,
        (hlarge P).mp hpl⟩, g, by rw [hlab P]⟩
    · rintro ⟨p, ⟨hpo, hpl⟩, g, rfl⟩
      obtain ⟨P, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht' p).mp hpo
      exact ⟨fr.primeAt t P, ⟨(fr.mem_oddSupport_twistAt hS hsec ht _).mpr ⟨P, rfl⟩,
        (hlarge P).mpr hpl⟩, g, by rw [hlab P]⟩
  unfold IsFull
  rw [hset]

end CubeFrame

theorem tableDecidesLocalData_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    TableDecidesLocalData := fun D fr _ _ ht ht' htab =>
  ⟨fun m v hv => fr.localAllowed_eq_of_table (hS D) (hsec D fr.d) ht ht' htab m v hv,
    fun _ _ _ _ hl => fr.isFull_iff_of_label (hS D) (hsec D fr.d) ht ht' hl⟩

end B0198.Moment.Cube
