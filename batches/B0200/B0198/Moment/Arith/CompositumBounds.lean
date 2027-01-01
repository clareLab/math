module

public import B0198.Moment.Arith.PrefixCompositum
public import B0198.Moment.Arith.CompositumCharacters
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open scoped Pointwise Classical

variable {D : Datum}

theorem inertia_le_iSup_prefixField (d : LowDatum D) {k : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Set Gal(D.L/D.F)) (P : ι → Fin k → PrimeIdeal D.F × PrimeIdeal D.F)
    (η : ι → Fin k → Gal(D.L/D.F) → ZMod 2) (f : ι → Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (R : Finset (PrimeIdeal D.F))
    (hηr : ∀ i j (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ l, q ≠ (P i l).1 ∧ q ≠ (P i l).2) →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i j g = 0)
    (hf : ∀ i, PrefixProblem d (E i) (P i) (η i) (f i))
    (hR : ∀ i j, (P i j).1 ∈ R ∧ (P i j).2 ∈ R)
    (hT : (⨆ i, prefixField d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup.Normal)
    (q : PrimeIdeal D.F) (hq : q ∉ enlargedSet D ∪ R) (Q : Ideal (𝓞 D.L)) (hQ : Q.IsPrime)
    (hl : Q.LiesOver q.asIdeal) :
    Q.inertia Gal(D.L/D.F) ≤ (⨆ i, prefixField d (η i) (f i)).fixingSubgroup := by
  have hqS : q ∉ enlargedSet D := fun h => hq (Finset.mem_union_left _ h)
  have hqR : q ∉ R := fun h => hq (Finset.mem_union_right _ h)
  obtain ⟨hP, hPl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨a, ha⟩ := absolute_prime_conjugacy D.F D.L q (primeAbove D.L q) Q hP hPl hQ hl
  have hbase : (primeAbove D.L q).inertia Gal(D.L/D.F) ≤
      (⨆ i, prefixField d (η i) (f i)).fixingSubgroup := by
    intro g hg
    rw [mem_fixingSubgroup_iSup]
    intro i
    refine prefixField_unramified d (E i) (P i) (η i) (f i) (hηr i) (hf i) q hqS
      (fun l => ⟨fun h => hqR (h ▸ (hR i l).1), fun h => hqR (h ▸ (hR i l).2)⟩) hg
  rw [← ha, Ideal.inertia_smul]
  rintro _ ⟨t, ht, rfl⟩
  exact hT.conj_mem t (hbase ht) a

theorem prefixCompositumBounds : PrefixCompositumBounds := by
  intro D d k K₀ S'
  have hTd := isStableLattice_of_mem_lowLattices D d.1.2
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField D hTd
  have : IsGalois D.F K₀ := isGalois_residualField hTd
  have : NumberField K₀ := NumberField.of_module_finite D.F K₀
  let r := (k + 2 ^ k * D.n) * 2 ^ k
  let Y := 2 ^ (Module.finrank D.F K₀ * (S'.card + 3 * k)) * Nat.card (powerClasses K₀ 2 ∅)
  refine ⟨(Y + 1) ^ 2 ^ r, ?_⟩
  intro ι _ _ E P η f R hι hη hηr hf hR hRk T U
  have hfa : ∀ i, IsLocallyConstant (f i) ∧
      ∀ g h, f i (g * h) = f i g + prefixAction D d.lattice (η i) g (f i h) :=
    fun i => ⟨(hf i).1, (hf i).2.1⟩
  obtain ⟨hfd, hgal, hK₀T, -, s, hs, hdeg⟩ := iSup_prefixField_structure d η f hη hfa
  have hsr : s ≤ r := hs.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hι))
  have hTn : (⨆ i, prefixField d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  have hA := fun q hq Q hQ hl =>
    inertia_le_iSup_prefixField d E P η f R hηr hf hR hTn q hq Q hQ hl
  obtain ⟨hWfin, hWcard⟩ := unramifiedCharacters_card_le K₀ T hK₀T hdeg (S' ∪ R) hA
  have hAcard : (S' ∪ R).card ≤ S'.card + 3 * k := (Finset.card_union_le _ _).trans (by omega)
  have hWJ : Nat.card (UnramifiedCharacters T (S' ∪ R)) ≤ (Y + 1) ^ 2 ^ r := by
    refine hWcard.trans ?_
    calc (2 ^ (Module.finrank D.F K₀ * (S' ∪ R).card) * Nat.card (powerClasses K₀ 2 ∅)) ^ 2 ^ s
        ≤ (Y + 1) ^ 2 ^ s := by
          apply Nat.pow_le_pow_left
          refine le_trans ?_ (Nat.le_succ Y)
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos
            (Nat.mul_le_mul_left _ hAcard))
      _ ≤ (Y + 1) ^ 2 ^ r :=
          Nat.pow_le_pow_right (Nat.succ_pos Y) (Nat.pow_le_pow_right two_pos hsr)
  have : DiscreteTopology ℤˣ := inferInstance
  let m : U → UnramifiedCharacters T (S' ∪ R) := fun ψ =>
    ⟨fun g => unitsSign (ψ.val g),
      ((IsLocallyConstant.iff_continuous _).mpr ψ.property.1).comp unitsSign,
      fun g h => by
        show unitsSign (ψ.val (g * h)) = unitsSign (ψ.val g) + unitsSign (ψ.val h)
        rw [map_mul, unitsSign_mul],
      fun q hq Q hQ hl g hg => by
        have hqS : q ∉ S' := fun h => hq (Finset.mem_union_left _ h)
        have hqR : q ∉ R := fun h => hq (Finset.mem_union_right _ h)
        exact unitsSign_eq_zero.mpr (ψ.property.2 q hqS hqR Q hQ hl g hg)⟩
  have minj : Function.Injective m := by
    intro ψ ψ' h
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    exact unitsSign_injective (congrFun (congrArg (fun z : UnramifiedCharacters T (S' ∪ R) =>
      z.val) h) g)
  have : NumberField T := NumberField.of_module_finite D.F T
  have hdy : ∀ q : PrimeIdeal D.F, (2 : 𝓞 D.F) ∈ q.asIdeal → q ∈ S' ∪ R := fun q h =>
    Finset.mem_union_left _ ((isEnlargedAll D).1 (D.dyadic q h))
  refine ⟨hfd, hgal, hK₀T, ⟨s, hsr, hdeg⟩, ⟨Finite.of_injective m minj,
    (Nat.card_le_card_of_injective m minj).trans hWJ⟩, ?_⟩
  exact (classGroup_quotient_card_le T (S' ∪ R) hdy).trans hWJ

end B0198.Moment.Arith
