module

public import B0198.Moment.Cube.MissingCorner

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

theorem prefixEntry_mixPoint (δ : Fin fr.k → Bool) (x y : B0198.Sums.Points fr.prefixAxes)
    (i : Fin fr.k) :
    fr.prefixEntry (mixPoint fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) δ x y) i =
      if δ i then fr.prefixEntry x i else fr.prefixEntry y i := by
  have h := pointValue_mixPoint fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) δ x y i
  unfold prefixEntry
  rw [h]
  split_ifs <;> rfl

theorem tupleAt_eq_some_iff {x : B0198.Sums.Points fr.prefixAxes} {a : fr.axisA.carrier}
    {b : fr.axisB.carrier} {t : ActiveTuple fr.k D.F} :
    fr.tupleAt x a b = some t ↔ (∀ i, fr.prefixEntry x i = some (t.1 i)) ∧
      padding D fr.k fr.X fr.recordA a = some t.2.1 ∧
        padding D fr.k fr.X fr.recordB b = some t.2.2 := by
  unfold tupleAt
  split_ifs with h
  · constructor
    · intro e
      obtain rfl := Option.some_injective _ e
      exact ⟨fun i => (Option.some_get _).symm, (Option.some_get _).symm,
        (Option.some_get _).symm⟩
    · rintro ⟨h1, h2, h3⟩
      refine congrArg some (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))
      · exact Option.some_injective _ ((Option.some_get _).trans (h1 i))
      · exact Option.some_injective _ ((Option.some_get _).trans h2)
      · exact Option.some_injective _ ((Option.some_get _).trans h3)
  · constructor
    · intro e
      cases e
    · rintro ⟨h1, h2, h3⟩
      exact (h ⟨fun i => by simp [h1 i], by simp [h2], by simp [h3]⟩).elim

theorem tupleAt_mixPoint {x y : B0198.Sums.Points fr.prefixAxes} {a r : fr.axisA.carrier}
    {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple fr.k D.F}
    (h₁ : (∀ i, fr.prefixEntry x i = some (t₁.1 i)) ∧
      padding D fr.k fr.X fr.recordA a = some t₁.2.1 ∧
        padding D fr.k fr.X fr.recordB b = some t₁.2.2)
    (h₀ : (∀ i, fr.prefixEntry y i = some (t₀.1 i)) ∧
      padding D fr.k fr.X fr.recordA r = some t₀.2.1 ∧
        padding D fr.k fr.X fr.recordB s = some t₀.2.2)
    (ε : Fin fr.k ⊕ Bool → Bool) :
    fr.tupleAt (mixPoint fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1)
      (fun i => ε (.inl i)) x y) (if ε (.inr false) then a else r)
        (if ε (.inr true) then b else s) = some (cornerAt t₀ t₁ ε) := by
  refine fr.tupleAt_eq_some_iff.mpr ⟨fun i => ?_, ?_, ?_⟩
  · rw [fr.prefixEntry_mixPoint (fun i => ε (.inl i)) x y i]
    cases h : ε (.inl i) <;> simp [cornerAt, h, h₁.1 i, h₀.1 i]
  · cases h : ε (.inr false) <;> simp [cornerAt, h, h₁.2.1, h₀.2.1]
  · cases h : ε (.inr true) <;> simp [cornerAt, h, h₁.2.2, h₀.2.2]

theorem representatives_top (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 2 ≤ fr.k) (spec : Specification fr) {t₀ t₁ : ActiveTuple fr.k D.F}
    (hex : ∀ y, positionPrime t₀ y ≠ positionPrime t₁ y)
    (hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε))
    (hadm₁ : fr.IsAdmissible t₁)
    (hold : ∀ (m : ℕ) ε, ε ≠ (fun _ => true) → ∀ v : Place D.F,
      (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
        localAllowed fr.d m (fr.twistAt (cornerAt t₀ t₁ ε)) v =
          localAllowed fr.d m (fr.twistAt t₁) v)
    (hpos : ∀ ε, ε ≠ (fun _ => true) → ∀ y, ε y = true →
      ∀ g : decomposition D.L (.inl (positionPrime t₁ y)),
        quadraticCharacter D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g.1 =
          quadraticCharacter D.L (fr.twistAt t₁) g.1)
    (h : ∀ ε, ε ≠ (fun _ => true) →
      ∃ c₂ ∈ representatives fr.d 2 (fr.twistAt (cornerAt t₀ t₁ ε)),
        fr.strictLabel 2 (cornerAt t₀ t₁ ε) c₂ = spec.column ∧
        (∀ g, residueMap D fr.d.lattice 2 1 (c₂ g) = fr.d.column g) ∧
        IsFull fr.d 2 fr.X (fr.twistAt (cornerAt t₀ t₁ ε)) c₂ ∧
        ∃ c₃ ∈ representatives fr.d 3 (fr.twistAt (cornerAt t₀ t₁ ε)),
          fr.strictLabel 3 (cornerAt t₀ t₁ ε) c₃ = spec.label ∧
          (∀ g, residueMap D fr.d.lattice 3 2 (c₃ g) = c₂ g) ∧
          ∀ ℓ ∈ spec.lifts,
            ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt (cornerAt t₀ t₁ ε)),
              fr.strictLabel (fr.k + 1) (cornerAt t₀ t₁ ε) c = ℓ ∧
              ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) = c₃ g) :
    ∃ c₂ ∈ representatives fr.d 2 (fr.twistAt t₁), fr.strictLabel 2 t₁ c₂ = spec.column ∧
      (∀ g, residueMap D fr.d.lattice 2 1 (c₂ g) = fr.d.column g) ∧
      IsFull fr.d 2 fr.X (fr.twistAt t₁) c₂ ∧
      ∃ c₃ ∈ representatives fr.d 3 (fr.twistAt t₁), fr.strictLabel 3 t₁ c₃ = spec.label ∧
        (∀ g, residueMap D fr.d.lattice 3 2 (c₃ g) = c₂ g) ∧
        ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt t₁),
          fr.strictLabel (fr.k + 1) t₁ c = ℓ ∧
          ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) = c₃ g := by
  have H : ∀ ε : Fin fr.k ⊕ Bool → Bool, ∃ c₂ : Gal(D.L/D.F) → Residue D fr.d.lattice 2,
      ∃ c₃ : Gal(D.L/D.F) → Residue D fr.d.lattice 3, ε ≠ (fun _ => true) →
      (c₂ ∈ representatives fr.d 2 (fr.twistAt (cornerAt t₀ t₁ ε)) ∧
        fr.strictLabel 2 (cornerAt t₀ t₁ ε) c₂ = spec.column ∧
        (∀ g, residueMap D fr.d.lattice 2 1 (c₂ g) = fr.d.column g) ∧
        IsFull fr.d 2 fr.X (fr.twistAt (cornerAt t₀ t₁ ε)) c₂) ∧
      (c₃ ∈ representatives fr.d 3 (fr.twistAt (cornerAt t₀ t₁ ε)) ∧
        fr.strictLabel 3 (cornerAt t₀ t₁ ε) c₃ = spec.label ∧
        ∀ g, residueMap D fr.d.lattice 3 2 (c₃ g) = c₂ g) ∧
      ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt (cornerAt t₀ t₁ ε)),
        fr.strictLabel (fr.k + 1) (cornerAt t₀ t₁ ε) c = ℓ ∧
          ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) = c₃ g := by
    intro ε
    by_cases hε : ε = fun _ => true
    · exact ⟨0, 0, fun h' => absurd hε h'⟩
    · obtain ⟨c₂, h2, hl2, hcol2, hfull, c₃, h3, hl3, hred3, hlift⟩ := h ε hε
      exact ⟨c₂, c₃, fun _ => ⟨⟨h2, hl2, hcol2, hfull⟩, ⟨h3, hl3, hred3⟩, hlift⟩⟩
  choose c₂ c₃ hc using H
  have hcol3 : ∀ ε, ε ≠ (fun _ => true) →
      ∀ g, residueMap D fr.d.lattice 3 1 (c₃ ε g) = fr.d.column g := by
    intro ε hε g
    rw [← residueMap_comp (j := 3) (l := 2) (m := 1) (by norm_num) (by norm_num),
      (hc ε hε).2.1.2.2 g, (hc ε hε).1.2.2.1 g]
  obtain ⟨hm2, hl2⟩ := missing_mem_representatives hS hsec hsep (j := 2) (by norm_num)
    (by omega) hex hadm hadm₁ (hold 2) hpos c₂ (fun ε hε => (hc ε hε).1.1) spec.column
    (fun ε hε => (hc ε hε).1.2.1) (fun ε hε => (hc ε hε).1.2.2.1)
  obtain ⟨hm3, hl3⟩ := missing_mem_representatives hS hsec hsep (j := 3) (by norm_num)
    (by omega) hex hadm hadm₁ (hold 3) hpos c₃ (fun ε hε => (hc ε hε).2.1.1) spec.label
    (fun ε hε => (hc ε hε).2.1.2.1) hcol3
  have hε₁ := update_ne_top (k := fr.k) (.inr false)
  refine ⟨fun g => missingValue fun ε => c₂ ε g, hm2, hl2, fun g => ?_, ?_,
    fun g => missingValue fun ε => c₃ ε g, hm3, hl3, fun g => ?_, fun ℓ hℓ => ?_⟩
  · show residueMap D fr.d.lattice 2 1 (missingValue fun ε => c₂ ε g) = _
    rw [residueMap_missingValue (by norm_num)]
    exact missingValue_const _ fun ε hε => (hc ε hε).1.2.2.1 g
  · exact (fr.isFull_iff_of_label hS hsec hadm₁ (hadm _ hε₁)
      (hl2.trans (hc _ hε₁).1.2.1.symm)).mpr (hc _ hε₁).1.2.2.2
  · show residueMap D fr.d.lattice 3 2 (missingValue fun ε => c₃ ε g) = _
    rw [residueMap_missingValue (by norm_num)]
    exact missingValue_congr fun ε hε => (hc ε hε).2.1.2.2 g
  · have H' : ∀ ε : Fin fr.k ⊕ Bool → Bool,
        ∃ c : Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1), ε ≠ (fun _ => true) →
          c ∈ representatives fr.d (fr.k + 1) (fr.twistAt (cornerAt t₀ t₁ ε)) ∧
          fr.strictLabel (fr.k + 1) (cornerAt t₀ t₁ ε) c = ℓ ∧
          ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) = c₃ ε g := by
      intro ε
      by_cases hε : ε = fun _ => true
      · exact ⟨0, fun h' => absurd hε h'⟩
      · obtain ⟨c, hc', hl, hr⟩ := (hc ε hε).2.2 ℓ hℓ
        exact ⟨c, fun _ => ⟨hc', hl, hr⟩⟩
    choose c hc' using H'
    have hcolk : ∀ ε, ε ≠ (fun _ => true) →
        ∀ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c ε g) = fr.d.column g := by
      intro ε hε g
      rw [← residueMap_comp (j := fr.k + 1) (l := 3) (m := 1) (by omega) (by norm_num),
        (hc' ε hε).2.2 g, hcol3 ε hε g]
    obtain ⟨hmk, hlk⟩ := missing_mem_representatives hS hsec hsep (j := fr.k + 1) (by omega)
      le_rfl hex hadm hadm₁ (hold (fr.k + 1)) hpos c (fun ε hε => (hc' ε hε).1) ℓ
      (fun ε hε => (hc' ε hε).2.1) hcolk
    refine ⟨_, hmk, hlk, fun g => ?_⟩
    show residueMap D fr.d.lattice (fr.k + 1) 3 (missingValue fun ε => c ε g) = _
    rw [residueMap_missingValue (by omega)]
    exact missingValue_congr fun ε hε => (hc' ε hε).2.2 g

end CubeFrame

end B0198.Moment.Cube
