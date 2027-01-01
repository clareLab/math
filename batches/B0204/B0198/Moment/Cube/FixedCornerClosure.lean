module

public import B0198.Moment.Cube.FixedPlaceTable
public import B0198.RamifiedCharacters.Arithmetic.DecompositionImage

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem quadraticCharacter_eq_on_decomposition {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal)
    (a a' : SquareClass F)
    (hτ : quadraticBit L a (selTau L q) = quadraticBit L a' (selTau L q))
    (hφ : quadraticBit L a (selPhi L q) = quadraticBit L a' (selPhi L q))
    (g : decomposition L (.inl q)) :
    quadraticCharacter L a g.1 = quadraticCharacter L a' g.1 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hτi, hτm⟩ := selTau_spec (L := L) q hq
  obtain ⟨hφF, hφd⟩ := selPhi_spec (L := L) q
  have hτd : selTau L q ∈ decomposition L (.inl q) := Ideal.inertia_le_stabilizer _ hτi
  let ψ : decomposition L (.inl q) →* ℤˣ :=
    (quadraticCharacter L a).comp (decomposition L (.inl q)).subtype *
      (quadraticCharacter L a').comp (decomposition L (.inl q)).subtype
  have hψlc : IsLocallyConstant ψ :=
    ((isLocallyConstant_quadraticCharacter a).comp_continuous continuous_subtype_val).mul
      ((isLocallyConstant_quadraticCharacter a').comp_continuous continuous_subtype_val)
  have one : ∀ x : decomposition L (.inl q), quadraticBit L a x.1 = quadraticBit L a' x.1 →
      ψ x = 1 := by
    intro x hx
    show quadraticCharacter L a x.1 * quadraticCharacter L a' x.1 = 1
    rw [quadraticCharacter_eq_of_quadraticBit hx, Int.units_mul_self]
  have h2 : ∀ z : ℤˣ, z ^ (2 ^ 1 : ℕ) = 1 := fun z => by rw [pow_one, Int.units_sq]
  obtain ⟨i, j, hij⟩ := (B0198.RamifiedCharacters.decomposition_image F L q (primeAbove L q)
    hq hP hl ⟨_, hτd⟩ ⟨_, hφd⟩ hτi hτm hφF 1 h2 ψ hψlc).2 g
  have hone : ψ g = 1 := by
    refine hij.trans ?_
    show ψ ⟨_, hτd⟩ ^ i * ψ ⟨_, hφd⟩ ^ j = 1
    rw [one ⟨_, hτd⟩ hτ, one ⟨_, hφd⟩ hφ, one_pow, one_pow, mul_one]
  have e : quadraticCharacter L a g.1 * quadraticCharacter L a' g.1 = 1 := hone
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at e
  exact e

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

theorem satisfiesFixed_top (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 2 ≤ fr.k) (spec : Specification fr) (t₀ t₁ : ActiveTuple fr.k D.F)
    (h : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cornerAt t₀ t₁ ε)) :
    fr.SatisfiesFixed spec t₁ := by
  by_cases hex : ∃ y, positionPrime t₀ y = positionPrime t₁ y
  · obtain ⟨y, hy⟩ := hex
    have := h _ (update_ne_top y)
    rwa [cornerAt_update_of_eq hy] at this
  simp only [not_exists] at hex
  have hk1 : 1 ≤ fr.k := by omega
  have hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε) :=
    fun ε hε => (h ε hε).1
  have hadm₁ := fr.admissible_top hk1 hadm
  have htab₁ := fr.table_top hk1 fr.fixedPlaceTable fun ε hε => (h ε hε).2.1
  have htab : ∀ ε, ε ≠ (fun _ => true) → ∀ P Q,
      fr.fixedPlaceTable (fr.primeAt (cornerAt t₀ t₁ ε) P) (fr.primeAt (cornerAt t₀ t₁ ε) Q) =
        fr.fixedPlaceTable (fr.primeAt t₁ P) (fr.primeAt t₁ Q) :=
    fun ε hε P Q => ((h ε hε).2.1 P Q).trans (htab₁ P Q).symm
  have hpos : ∀ ε, ε ≠ (fun _ => true) → ∀ y, ε y = true →
      ∀ g : decomposition D.L (.inl (positionPrime t₁ y)),
        quadraticCharacter D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g.1 =
          quadraticCharacter D.L (fr.twistAt t₁) g.1 := by
    intro ε hε y hεy g
    have hq := positionPrime_not_mem hadm₁ y
    have hsc : ∀ y', sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y') 1
          (selPhi D.L (positionPrime t₁ y)) =
          sectionScalar fr.d (positionPrime t₁ y') 1 (selPhi D.L (positionPrime t₁ y)) ∧
        sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y') 1
          (selTau D.L (positionPrime t₁ y)) =
          sectionScalar fr.d (positionPrime t₁ y') 1 (selTau D.L (positionPrime t₁ y)) := by
      intro y'
      have h1 := congrArg TableEntry.scalar (htab ε hε (.inr y') (.inr y))
      simp only [CubeFrame.fixedPlaceTable, fr.primeAt_inr, positionPrime_cornerAt_true hεy,
        Prod.mk.injEq] at h1
      exact h1
    have bit : ∀ x, (∀ y', sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y') 1 x =
        sectionScalar fr.d (positionPrime t₁ y') 1 x) →
        quadraticBit D.L (fr.twistAt (cornerAt t₀ t₁ ε)) x =
          quadraticBit D.L (fr.twistAt t₁) x := by
      intro x hx
      rw [fr.quadraticBit_twistAt_position hS hsec (hadm ε hε),
        fr.quadraticBit_twistAt_position hS hsec hadm₁, Finset.sum_congr rfl fun y' _ => hx y']
    exact quadraticCharacter_eq_on_decomposition _ (odd_of_not_mem_enlargedSet hS hq) _ _
      (bit _ fun y' => (hsc y').2) (bit _ fun y' => (hsc y').1) g
  exact ⟨hadm₁, htab₁, fr.representatives_top hS hsec hsep hk spec hex hadm hadm₁
    (fun m ε hε v hv =>
      fr.localAllowed_eq_of_fixedTable hS hsec (hadm ε hε) hadm₁ (htab ε hε) m v hv)
    hpos fun ε hε => (h ε hε).2.2⟩

end CubeFrame

theorem missingCornerClosure_of (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    MissingCornerClosure := by
  intro D fr spec hk x y a r b s _ _ _ hbd
  have hS := hbig D
  have hsep := isSeparating_separatingSet hTame hS fr.d fr.inactive
  have hF := (faces_iff fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) _ x y).mp hbd.1
  have hC := (corners_iff fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) _ x y).mp
    hbd.2
  obtain ⟨tA, htA, -⟩ := (hC fun _ => true).1
  obtain ⟨tB, htB, -⟩ := (hC fun _ => true).2.1
  obtain ⟨tC, htC, -⟩ := (hC fun _ => false).2.2
  replace htA := fr.tupleAt_eq_some_iff.mp htA
  replace htB := fr.tupleAt_eq_some_iff.mp htB
  replace htC := fr.tupleAt_eq_some_iff.mp htC
  let t₁ : ActiveTuple fr.k D.F := (tA.1, tB.2.1, tA.2.2)
  have h₁ : (∀ i, fr.prefixEntry x i = some (t₁.1 i)) ∧
      padding D fr.k fr.X fr.recordA a = some t₁.2.1 ∧
        padding D fr.k fr.X fr.recordB b = some t₁.2.2 := by
    refine ⟨fun i => ?_, htB.2.1, htA.2.2⟩
    have e := htA.1 i
    rwa [fr.prefixEntry_mixPoint (fun _ => true) x y i, ite_eq_left rfl] at e
  have h₀ : (∀ i, fr.prefixEntry y i = some (tC.1 i)) ∧
      padding D fr.k fr.X fr.recordA r = some tC.2.1 ∧
        padding D fr.k fr.X fr.recordB s = some tC.2.2 := by
    refine ⟨fun i => ?_, htC.2.1, htC.2.2⟩
    have e := htC.1 i
    rwa [fr.prefixEntry_mixPoint (fun _ => false) x y i, ite_eq_right Bool.false_ne_true] at e
  have hcorner : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cornerAt tC t₁ ε) := by
    intro ε hε
    have hv := fr.tupleAt_mixPoint h₁ h₀ ε
    have hspec : fr.specifiedFixed spec
        (mixPoint fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1)
          (fun i => ε (.inl i)) x y) (if ε (.inr false) then a else r)
          (if ε (.inr true) then b else s) := by
      cases hA : ε (.inr false) <;> cases hB : ε (.inr true)
      · exact (hC _).2.2
      · exact (hC _).1
      · exact (hC _).2.1
      · refine hF _ fun e => hε (funext fun z => ?_)
        rcases z with i | z
        · exact congrFun e i
        · cases z
          · exact hA
          · exact hB
    obtain ⟨t, ht, hsat⟩ := hspec
    rw [hv] at ht
    obtain rfl := Option.some_injective _ ht
    exact hsat
  exact ⟨t₁, fr.tupleAt_eq_some_iff.mpr h₁,
    fr.satisfiesFixed_top hS (hsec D fr.d) hsep (by omega) spec tC t₁ hcorner⟩

end B0198.Moment.Cube
