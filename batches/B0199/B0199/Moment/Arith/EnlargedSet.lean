module

public import B0199.Moment.Arith.Lattices
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter
open scoped nonZeroDivisors

theorem exists_primes_principal (F K : Type*) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] :
    ∃ S : Finset (PrimeIdeal F), ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ p ∈ S, ∀ x ∈ p.asIdeal,
        ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap F K (algebraMap (𝓞 F) F x)) ∧
      (I * J).IsPrincipal := by
  classical
  choose J hJ using ClassGroup.mk0_surjective (R := 𝓞 K)
  have hJ0 : ∀ c, (J c : Ideal (𝓞 K)) ≠ ⊥ := fun c => nonZeroDivisors.coe_ne_zero (J c)
  have hne : ∀ c, (J c : Ideal (𝓞 K)).under (𝓞 F) ≠ ⊥ := fun c h =>
    hJ0 c (Ideal.eq_bot_of_under_eq_bot h)
  have hfin : ∀ c, {v : PrimeIdeal F | v.asIdeal ∣ (J c : Ideal (𝓞 K)).under (𝓞 F)}.Finite :=
    fun c => Ideal.finite_factors (hne c)
  refine ⟨Finset.univ.biUnion fun c => (hfin c).toFinset, fun I hI => ?_⟩
  have hI0 : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI
  set c := (ClassGroup.mk0 ⟨I, hI0⟩)⁻¹ with hc
  refine ⟨J c, hJ0 c, fun Q hQ hJQ => ?_, ?_⟩
  · have hQ0 : Q ≠ ⊥ := fun h => hJ0 c (le_bot_iff.mp (h ▸ hJQ))
    let v : PrimeIdeal F := ⟨Q.under (𝓞 F), inferInstance,
      fun h => hQ0 (Ideal.eq_bot_of_under_eq_bot h)⟩
    refine ⟨v, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, (hfin c).mem_toFinset.mpr ?_⟩,
      fun x hx => ⟨algebraMap (𝓞 F) (𝓞 K) x, hx, ?_⟩⟩
    · exact Ideal.dvd_iff_le.mpr (Ideal.comap_mono hJQ)
    · rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F K]
  · have hmem : I * (J c : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ := mul_mem hI0 (J c).2
    rw [← ClassGroup.mk0_eq_one_iff hmem]
    have e : (⟨I * (J c : Ideal (𝓞 K)), hmem⟩ : (Ideal (𝓞 K))⁰) = ⟨I, hI0⟩ * J c := rfl
    rw [e, map_mul, hJ, hc, mul_inv_cancel]

theorem finite_le_of_finiteDimensional {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] (K₀ : IntermediateField F L) [FiniteDimensional F K₀] :
    {K : IntermediateField F L | K ≤ K₀}.Finite := by
  set N := K₀.fixingSubgroup
  have hopen : IsOpen (N : Set Gal(L/F)) := K₀.fixingSubgroup_isOpen
  have : Finite (Gal(L/F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N hopen
  have key : ∀ M : IntermediateField F L, M ≤ K₀ → ∀ g : Gal(L/F),
      g ∈ M.fixingSubgroup ↔
        (QuotientGroup.mk g : Gal(L/F) ⧸ N) ∈ QuotientGroup.mk '' (M.fixingSubgroup : Set _) := by
    intro M hM g
    constructor
    · intro hg
      exact ⟨g, hg, rfl⟩
    · rintro ⟨h, hh, he⟩
      have hNM : N ≤ M.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hM
      have hn : h⁻¹ * g ∈ N := QuotientGroup.eq.mp he
      simpa using mul_mem hh (hNM hn)
  refine Set.Finite.of_injOn (f := fun K : IntermediateField F L =>
      (QuotientGroup.mk '' (K.fixingSubgroup : Set Gal(L/F)) : Set (Gal(L/F) ⧸ N)))
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro K hK K' hK' heq
  have hfix : K.fixingSubgroup = K'.fixingSubgroup := by
    ext g
    rw [key K hK, key K' hK']
    exact Iff.of_eq (congrArg (fun s : Set (Gal(L/F) ⧸ N) => (QuotientGroup.mk g) ∈ s) heq)
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, ← InfiniteGalois.fixedField_fixingSubgroup K',
    hfix]

theorem finite_ramified {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (χ : PChar p F L) :
    {q : PrimeIdeal F | ramifiedAt p L χ q}.Finite := by
  have hopen : IsOpen (χ.1.ker : Set Gal(L/F)) := by
    rw [MonoidHom.coe_ker]
    exact χ.2.isOpen_fiber 1
  refine (finite_not_inertia_le χ.1.ker hopen).subset fun q hq => ?_
  obtain ⟨g, hg, hne⟩ := hq
  exact fun hle => hne (hle hg)

variable (D : Datum)

instance datum_neZero : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩

def extRep : Gal(D.L/D.F) × Multiplicative (ZMod D.p) →* Module.End ℚ_[D.p] (SpaceP D.p D.n) where
  toFun x := D.Z ^ (Multiplicative.toAdd x.2).val * D.ρ x.1
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ZMod.val_add, Z_pow_mod, map_mul, pow_add]
    have hc := (Z_pow_commute D (Multiplicative.toAdd y.2).val x.1).eq
    simp only [mul_assoc]
    rw [← mul_assoc (D.ρ x.1), ← hc, mul_assoc]

theorem extRep_one_left (a : Multiplicative (ZMod D.p)) (hx : a = Multiplicative.ofAdd 1)
    (x : SpaceP D.p D.n) : extRep D (1, a) x = D.Z x := by
  subst hx
  simp [extRep, ZMod.val_one]

theorem extRep_one_right (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n) :
    extRep D (g, 1) x = D.ρ g x := by
  simp [extRep]

theorem lowLattices_spec : (∀ T ∈ lowLattices D, IsStableLatticeP D.p D.ρ D.Z T) ∧
    ∀ T, IsStableLatticeP D.p D.ρ D.Z T → ∃ T₀ ∈ lowLattices D,
      ∃ e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ (∀ x, e (D.Z x) = D.Z (e x)) ∧ T = e '' T₀ := by
  have semi : ∀ W : Submodule ℚ_[D.p] (SpaceP D.p D.n), (∀ g, ∀ x ∈ W, extRep D g x ∈ W) →
      ∃ U : Submodule ℚ_[D.p] (SpaceP D.p D.n), IsCompl W U ∧
        ∀ g, ∀ x ∈ U, extRep D g x ∈ U := by
    intro W hW
    obtain ⟨U, hc, hρ, hZ⟩ := D.semisimple W
      (fun g x hx => by simpa [extRep_one_right] using hW (g, 1) x hx)
      (fun x hx => by
        simpa [extRep_one_left D _ rfl] using hW (1, Multiplicative.ofAdd 1) x hx)
    exact ⟨U, hc, fun g x hx =>
      Z_pow_mem_of_stable D (U := (U : Set (SpaceP D.p D.n))) hZ _ _ (hρ g.1 x hx)⟩
  obtain ⟨s, fin, mem, rep⟩ :=
    B0198.RamifiedCharacters.stable_lattice_finiteness D.p D.n (extRep D) semi
  have conv : ∀ T : Set (SpaceP D.p D.n), (∀ g, ∀ x ∈ T, extRep D g x ∈ T) →
      (∀ g, ∀ x ∈ T, D.ρ g x ∈ T) ∧ ∀ x ∈ T, D.Z x ∈ T := fun T hT =>
    ⟨fun g x hx => by simpa [extRep_one_right] using hT (g, 1) x hx,
      fun x hx => by simpa [extRep_one_left D _ rfl] using hT (1, Multiplicative.ofAdd 1) x hx⟩
  unfold lowLattices
  refine Classical.epsilon_spec (p := fun s : Finset (Set (SpaceP D.p D.n)) =>
    (∀ T ∈ s, IsStableLatticeP D.p D.ρ D.Z T) ∧
    ∀ T, IsStableLatticeP D.p D.ρ D.Z T → ∃ T₀ ∈ s,
      ∃ e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ (∀ x, e (D.Z x) = D.Z (e x)) ∧ T = e '' T₀)
    ⟨fin.toFinset, fun T hT => ?_, fun T hT => ?_⟩
  · obtain ⟨hM, hst⟩ := mem T (fin.mem_toFinset.mp hT)
    exact ⟨hM, conv T hst⟩
  · obtain ⟨⟨M, rfl⟩, hρ, hZ⟩ := hT
    obtain ⟨T₀, h₀, e, he, eq⟩ := rep M (fun g x hx => by
      change (D.Z ^ _ * D.ρ g.1) x ∈ _
      rw [mul_apply_eq_comp]
      exact Z_pow_mem_of_stable D hZ _ _ (hρ g.1 x hx))
    refine ⟨T₀, fin.mem_toFinset.mpr h₀, e, fun g x => ?_, fun x => ?_, eq⟩
    · simpa [extRep_one_right] using he (g, 1) x
    · simpa [extRep_one_left D _ rfl] using he (1, Multiplicative.ofAdd 1) x

theorem finiteDimensional_of_mem_classFields {K : IntermediateField D.F D.L}
    (hK : K ∈ classFields D) : FiniteDimensional D.F K := by
  obtain ⟨T, hT, hle⟩ := hK
  have := finiteDimensional_residualField D T ((lowLattices_spec D).1 T hT)
  refine (InfiniteGalois.isOpen_iff_finite K).mp ?_
  exact Subgroup.isOpen_mono (IntermediateField.fixingSubgroup_antitone hle)
    (residualField D T).fixingSubgroup_isOpen

theorem classFields_finite : (classFields D).Finite := by
  have hsub : classFields D ⊆ ⋃ T ∈ (lowLattices D : Set (Set (SpaceP D.p D.n))),
      {K : IntermediateField D.F D.L | K ≤ residualField D T} := by
    rintro K ⟨T, hT, hle⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr hT) hle
  refine Set.Finite.subset ((lowLattices D).finite_toSet.biUnion fun T hT => ?_) hsub
  have := finiteDimensional_residualField D T ((lowLattices_spec D).1 T hT)
  exact finite_le_of_finiteDimensional _

theorem finite_primes_above_p : {q : PrimeIdeal D.F | (D.p : 𝓞 D.F) ∈ q.asIdeal}.Finite := by
  have hp : (D.p : 𝓞 D.F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero
  have hspan : Ideal.span {(D.p : 𝓞 D.F)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hspan).subset fun q hq => ?_
  exact Ideal.dvd_span_singleton.mpr hq

theorem exists_isEnlargedSet : ∃ S' : Finset (PrimeIdeal D.F), IsEnlargedSet D S' := by
  classical
  have hfin := classFields_finite D
  have hS : ∀ K : IntermediateField D.F D.L, ∃ S : Finset (PrimeIdeal D.F), K ∈ classFields D →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
        (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ q ∈ S, ∀ x ∈ q.asIdeal,
          ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap D.F K (algebraMap (𝓞 D.F) D.F x)) ∧
        (I * J).IsPrincipal := by
    intro K
    by_cases hK : K ∈ classFields D
    · have := finiteDimensional_of_mem_classFields D hK
      have : NumberField K := NumberField.of_module_finite D.F K
      obtain ⟨S, hS⟩ := exists_primes_principal D.F K
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hK⟩
  choose SK hSK using hS
  have hpf := finite_primes_above_p D
  have hram : ∀ d : LowDatum D, {q : PrimeIdeal D.F | ramifiedAt D.p D.L (refChar d) q}.Finite :=
    fun d => finite_ramified (refChar d)
  refine ⟨D.S ∪ hpf.toFinset ∪ Finset.univ.biUnion (fun d => (hram d).toFinset) ∪
    hfin.toFinset.biUnion SK, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hq))
  · intro q hq
    simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inl (Or.inr hq))
  · intro d q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr ⟨d, Finset.mem_univ _, hq⟩)
  · intro K hK I hI
    obtain ⟨J, hJ, hQ, hP⟩ := hSK K hK I hI
    refine ⟨J, hJ, fun Q hQp hJQ => ?_, hP⟩
    obtain ⟨q, hq, hx⟩ := hQ Q hQp hJQ
    refine ⟨q, ?_, hx⟩
    simp only [Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    exact Or.inr ⟨K, hK, hq⟩

theorem enlargedSetSpec : EnlargedSetSpec := fun D =>
  Classical.epsilon_spec (exists_isEnlargedSet D)

end B0199.Moment.Arith
