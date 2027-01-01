module

public import B0199.Statements.Defs
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L] [IsAlgClosure F L]

omit [NumberField F] [IsAlgClosure F L] in
theorem isOpen_ker (χ : PChar p F L) : IsOpen (χ.1.ker : Set Gal(L/F)) := by
  have := χ.2.isOpen_fiber 1
  exact this

def closedKer (χ : PChar p F L) : ClosedSubgroup Gal(L/F) :=
  ⟨χ.1.ker, Subgroup.isClosed_of_isOpen _ (isOpen_ker χ)⟩

instance (χ : PChar p F L) : (closedKer χ).Normal := MonoidHom.normal_ker χ.1

theorem fixingSubgroup_fieldOf (χ : PChar p F L) :
    (fieldOf p L χ).fixingSubgroup = χ.1.ker :=
  InfiniteGalois.fixingSubgroup_fixedField (closedKer χ)

theorem finiteDimensional_fieldOf (χ : PChar p F L) : FiniteDimensional F (fieldOf p L χ) := by
  refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
  rw [fixingSubgroup_fieldOf]
  exact isOpen_ker χ

theorem isGalois_fieldOf (χ : PChar p F L) : IsGalois F (fieldOf p L χ) := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ?_
  rw [fixingSubgroup_fieldOf]
  exact MonoidHom.normal_ker χ.1

omit [Fact p.Prime] in
theorem card_multiplicative_zmod : Nat.card (Multiplicative (ZMod p)) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

omit [NumberField F] [IsAlgClosure F L] in
theorem surjective_of_ne_one (χ : PChar p F L) (hχ : χ.1 ≠ 1) : Function.Surjective χ.1 := by
  rw [← MonoidHom.range_eq_top]
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime :=
    ⟨by rw [card_multiplicative_zmod]; exact Fact.out⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card χ.1.range with h | h
  · exfalso
    apply hχ
    ext g
    have : χ.1 g ∈ χ.1.range := ⟨g, rfl⟩
    rw [h, Subgroup.mem_bot] at this
    rw [this]
    rfl
  · exact h

theorem finrank_fieldOf (χ : PChar p F L) (hχ : χ.1 ≠ 1) :
    Module.finrank F (fieldOf p L χ) = p := by
  have := finiteDimensional_fieldOf χ
  have := isGalois_fieldOf χ
  rw [← IsGalois.card_aut_eq_finrank]
  have e1 : Gal(L/F) ⧸ χ.1.ker ≃* Gal(fieldOf p L χ/F) :=
    InfiniteGalois.normalAutEquivQuotient (closedKer χ)
  have e2 : Gal(L/F) ⧸ χ.1.ker ≃* Multiplicative (ZMod p) :=
    QuotientGroup.quotientKerEquivOfSurjective χ.1 (surjective_of_ne_one χ hχ)
  rw [← Nat.card_congr e1.toEquiv, Nat.card_congr e2.toEquiv, card_multiplicative_zmod]

theorem exists_character_of_field (B : IntermediateField F L) [FiniteDimensional F B]
    [IsGalois F B] (hB : Module.finrank F B = p) :
    ∃ χ : PChar p F L, χ.1 ≠ 1 ∧ fieldOf p L χ = B := by
  have hcard : Nat.card Gal(B/F) = p := by rw [IsGalois.card_aut_eq_finrank, hB]
  let e : Gal(B/F) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard
    card_multiplicative_zmod
  let χ₀ : Gal(L/F) →* Multiplicative (ZMod p) := e.toMonoidHom.comp (AlgEquiv.restrictNormalHom B)
  have hker : χ₀.ker = B.fixingSubgroup := by
    rw [← B.restrictNormalHom_ker]
    ext g
    simp only [MonoidHom.mem_ker, χ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact e.map_eq_one_iff
  have hopen : IsOpen (χ₀.ker : Set Gal(L/F)) := by
    rw [hker]
    exact (InfiniteGalois.isOpen_iff_finite B).mpr inferInstance
  have hlc : IsLocallyConstant χ₀ := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun h => g * h) '' (χ₀.ker : Set Gal(L/F)), ?_, hopen.leftCoset g,
      ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
    rw [map_mul, (MonoidHom.mem_ker).mp hh, mul_one, hg]
  refine ⟨⟨χ₀, hlc⟩, ?_, ?_⟩
  · intro h1
    have htop : B.fixingSubgroup = ⊤ := by
      rw [← hker]
      rw [show χ₀ = 1 from h1, MonoidHom.ker_one]
    have hbot : B = ⊥ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup B, htop]
      exact InfiniteGalois.fixedField_bot
    rw [hbot, IntermediateField.finrank_bot] at hB
    exact (Fact.out : p.Prime).one_lt.ne hB
  · change IntermediateField.fixedField χ₀.ker = B
    rw [hker]
    exact InfiniteGalois.fixedField_fixingSubgroup B

end B0199.Cyclic
