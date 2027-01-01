module

public import B0198.Moment.Local.InertiaTransfer
public import B0198.Arithmetic.UnitOrthogonality
public import B0198.Arithmetic.SUnitRank
public import B0198.Arithmetic.PowerClasses
public import B0198.Arithmetic.SUnitExtension
public import B0198.Arithmetic.PrimeFibers
public import B0198.RamifiedCharacters.Arithmetic.AdicEmbedding
public import B0198.Statements.Main
public import B0198.Moment.Defs
import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0198.Moment.Local

open B0198.Arithmetic NumberField IsDedekindDomain HeightOneSpectrum
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem algebraMap_integers {K : Type} [Field K] [NumberField K] [Algebra F K] (x : 𝓞 F) :
    algebraMap F K (algebraMap (𝓞 F) F x) =
      algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) x) :=
  (IsScalarTower.algebraMap_apply (𝓞 F) F K x).symm.trans
    (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K x)

theorem primesOver_finite (K : Type) [Field K] [NumberField K] [Algebra F K]
    (S : Finset (PrimeIdeal F)) :
    {r : PrimeIdeal K | ∃ s ∈ S, r.asIdeal.under (𝓞 F) = s.asIdeal}.Finite := by
  have hq : ∀ q : PrimeIdeal F, ∃ x : 𝓞 F, x ∈ q.asIdeal ∧ x ≠ 0 :=
    fun q => Submodule.exists_mem_ne_zero_of_ne_bot q.ne_bot
  choose x hx hx0 using hq
  have hne : ∀ q, algebraMap F K (algebraMap (𝓞 F) F (x q)) ≠ 0 := fun q =>
    (map_ne_zero _).2 fun h => hx0 q ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  refine (Set.Finite.biUnion (s := (S : Set (PrimeIdeal F))) S.finite_toSet
    fun q _ => finite_valuation_support (K := K) _ (hne q)).subset ?_
  rintro P ⟨q, hq, hP⟩
  refine Set.mem_biUnion hq ?_
  show P.valuation K (algebraMap F K (algebraMap (𝓞 F) F (x q))) ≠ 1
  have hmem : algebraMap (𝓞 F) (𝓞 K) (x q) ∈ P.asIdeal := by
    rw [← Ideal.mem_comap]
    change x q ∈ P.asIdeal.under (𝓞 F)
    rw [hP]
    exact hx q
  rw [algebraMap_integers, Ne, valuation_eq_one_iff_notMem]
  exact not_not.2 hmem

def primesOverSet (K : Type) [Field K] [NumberField K] [Algebra F K]
    (S : Finset (PrimeIdeal F)) : Finset (PrimeIdeal K) :=
  (primesOver_finite K S).toFinset

theorem mem_primesOverSet {K : Type} [Field K] [NumberField K] [Algebra F K]
    {S : Finset (PrimeIdeal F)} {r : PrimeIdeal K} :
    r ∈ primesOverSet K S ↔ ∃ s ∈ S, r.asIdeal.under (𝓞 F) = s.asIdeal :=
  (primesOver_finite K S).mem_toFinset

theorem not_mem_primesOverSet {K : Type} [Field K] [NumberField K] [Algebra F K]
    {S : Finset (PrimeIdeal F)} {r : PrimeIdeal K} :
    r ∉ primesOverSet K S ↔ ∀ s ∈ S, r.asIdeal.under (𝓞 F) ≠ s.asIdeal := by
  rw [mem_primesOverSet]
  push Not
  rfl

theorem exists_outside_generator (K : Type) [Field K] [NumberField K] [Algebra F K]
    (S : Finset (PrimeIdeal F))
    (hcl : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ p ∈ S, ∀ x ∈ p.asIdeal,
        ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap F K (algebraMap (𝓞 F) F x)) ∧
      (I * J).IsPrincipal)
    (Q : PrimeIdeal K) : ∃ a : Kˣ, ∀ r : PrimeIdeal K,
      (∀ s ∈ S, r.asIdeal.under (𝓞 F) ≠ s.asIdeal) →
        ord r a = if r.asIdeal = Q.asIdeal then 1 else 0 := by
  classical
  obtain ⟨J, hJ, hJS, hp⟩ := hcl Q.asIdeal Q.ne_bot
  obtain ⟨α, hα⟩ := hp.principal
  have hn : Q.asIdeal * J ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.mul_eq_bot]
    push Not
    exact ⟨Q.ne_bot, hJ⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hn
    rw [hα, Ideal.zero_eq_bot]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K α) (by simpa using hα0), fun r hr => ?_⟩
  have hspan : Ideal.span {α} = Q.asIdeal * J := hα.symm
  have hJr : multiplicity r.asIdeal J = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro hd
    obtain ⟨p, hpS, hpx⟩ := hJS r.asIdeal r.isPrime (Ideal.le_of_dvd hd)
    apply hr p hpS
    have hle : p.asIdeal ≤ r.asIdeal.under (𝓞 F) := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hpx x hx
      have e : algebraMap (𝓞 F) (𝓞 K) x = y := by
        apply IsFractionRing.injective (𝓞 K) K
        rw [hyx, algebraMap_integers]
      change algebraMap (𝓞 F) (𝓞 K) x ∈ r.asIdeal
      rw [e]
      exact hy
    exact (p.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  rw [ord_integral r α hα0, hspan, multiplicity_mul r.prime
    (FiniteMultiplicity.of_prime_left r.prime hn), prime_multiplicity, hJr, add_zero]
  by_cases h : r = Q
  · subst h
    simp
  · have h' : r.asIdeal ≠ Q.asIdeal := fun e => h (HeightOneSpectrum.ext e)
    simp [h, h']

theorem outsidePrincipal_primesOverSet (K : Type) [Field K] [NumberField K] [Algebra F K]
    (S : Finset (PrimeIdeal F))
    (hcl : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ p ∈ S, ∀ x ∈ p.asIdeal,
        ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap F K (algebraMap (𝓞 F) F x)) ∧
      (I * J).IsPrincipal) :
    outsidePrincipal (primesOverSet K S) := by
  classical
  intro Q _
  obtain ⟨a, ha⟩ := exists_outside_generator K S hcl Q
  refine ⟨a, fun r hr => ?_⟩
  rw [ha r (not_mem_primesOverSet.mp hr)]
  by_cases h : r = Q
  · subst h
    simp
  · have h' : r.asIdeal ≠ Q.asIdeal := fun e => h (HeightOneSpectrum.ext e)
    simp [h, h']

theorem dyadic_mem_primesOverSet (K : Type) [Field K] [NumberField K] [Algebra F K]
    {S : Finset (PrimeIdeal F)} (hd : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    (r : PrimeIdeal K) (hr : (2 : 𝓞 K) ∈ r.asIdeal) : r ∈ primesOverSet K S := by
  refine mem_primesOverSet.mpr ⟨HeightOneSpectrum.under (𝓞 F) r, hd _ ?_, rfl⟩
  change algebraMap (𝓞 F) (𝓞 K) 2 ∈ r.asIdeal
  rwa [map_ofNat]

theorem ord_pow_units {K : Type} [Field K] [NumberField K] (p : PrimeIdeal K) (x : Kˣ) (n : ℕ) :
    ord p (x ^ n) = n * ord p x := by
  unfold ord
  rw [map_pow, toAdd_pow, nsmul_eq_mul, mul_neg]

theorem ord_mul_units {K : Type} [Field K] [NumberField K] (p : PrimeIdeal K) (x y : Kˣ) :
    ord p (x * y) = ord p x + ord p y := by
  unfold ord
  rw [map_mul, toAdd_mul, neg_add]

theorem integral_of_ord_nonneg {K : Type} [Field K] [NumberField K] (x : Kˣ)
    (h : ∀ p : PrimeIdeal K, 0 ≤ ord p x) : IsIntegral ℤ (x : K) := by
  obtain ⟨y, hy⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K) fun p => by
    rw [ord_valuation]
    exact WithZero.exp_le_one_iff.mpr (by linarith [h p])
  rw [← hy]
  exact RingOfIntegers.isIntegral_coe y

theorem isSIntegral_of_ord {L : Type} [Field L] [Algebra F L] (K : IntermediateField F L)
    [NumberField K] (S : Finset (PrimeIdeal F)) (z : Kˣ)
    (hz : ∀ r : PrimeIdeal K, r ∉ primesOverSet K S → ord r z = 0) :
    B0198.Moment.IsSIntegral S ((z : K) : L) := by
  classical
  have h1 : 1 ≤ Fintype.card (ClassGroup (𝓞 F)) := Fintype.card_pos
  choose x hx using fun s : PrimeIdeal F => exists_ord_classNumber s
  let π : Fˣ := ∏ s ∈ S, x s
  have hπ (q : PrimeIdeal F) : ord q π =
      if q ∈ S then (Fintype.card (ClassGroup (𝓞 F)) : ℤ) else 0 := by
    rw [ord_prod]
    simp only [hx, Finset.sum_ite_eq]
  let N : ℕ := ∑ r ∈ primesOverSet K S, (ord r z).natAbs
  let πK : Kˣ := Units.map (algebraMap F K : F →* K) π
  have hπK (r : PrimeIdeal K) : ord r πK =
      (r.asIdeal.ramificationIdx (𝓞 F) : ℤ) * ord (HeightOneSpectrum.under (𝓞 F) r) π :=
    ord_extension (p := HeightOneSpectrum.under (𝓞 F) r) (q := r) ⟨r.isPrime, ⟨rfl⟩⟩ π
  obtain ⟨s₀, hs₀⟩ := mem_integers_of_valuation_le_one (R := 𝓞 F) F (π : F) fun q => by
    rw [ord_valuation, hπ, WithZero.exp_le_one_iff]
    split <;> simp
  let s : 𝓞 F := s₀ ^ N
  have hsF : algebraMap (𝓞 F) F s = ((π ^ N : Fˣ) : F) := by
    simp [s, hs₀]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro e
    have := congrArg (algebraMap (𝓞 F) F) e
    rw [hsF, map_zero] at this
    exact Units.ne_zero _ this
  · intro q hq
    by_contra hqS
    have hv : q.valuation F (algebraMap (𝓞 F) F s) < 1 := (valuation_lt_one_iff_mem q s).mpr hq
    rw [hsF, ord_valuation, ord_pow_units, hπ, ite_eq_right hqS, mul_zero, neg_zero,
      WithZero.exp_zero] at hv
    exact lt_irrefl _ hv
  · let w : Kˣ := πK ^ N * z
    have hw : IsIntegral ℤ (w : K) := by
      refine integral_of_ord_nonneg w fun r => ?_
      rw [ord_mul_units, ord_pow_units, hπK]
      by_cases hr : r ∈ primesOverSet K S
      · obtain ⟨t, ht, hrt⟩ := mem_primesOverSet.mp hr
        have hu : HeightOneSpectrum.under (𝓞 F) r = t := HeightOneSpectrum.ext hrt
        rw [hu, hπ, ite_eq_left ht]
        have he : 1 ≤ r.asIdeal.ramificationIdx (𝓞 F) :=
          Ideal.ramificationIdx_pos (𝓞 F) r.asIdeal
        have hN : (ord r z).natAbs ≤ N :=
          Finset.single_le_sum (f := fun r => (ord r z).natAbs) (fun _ _ => Nat.zero_le _) hr
        have h2 : (1 : ℤ) ≤ (r.asIdeal.ramificationIdx (𝓞 F) : ℤ) *
            (Fintype.card (ClassGroup (𝓞 F)) : ℤ) := by
          have : (1 : ℤ) ≤ r.asIdeal.ramificationIdx (𝓞 F) := by exact_mod_cast he
          have : (1 : ℤ) ≤ Fintype.card (ClassGroup (𝓞 F)) := by exact_mod_cast h1
          nlinarith
        have h3 : -(ord r z) ≤ (N : ℤ) :=
          (neg_le_abs (ord r z)).trans (by rw [Int.abs_eq_natAbs]; exact_mod_cast hN)
        have h0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
        nlinarith
      · rw [hz r hr]
        have hu : HeightOneSpectrum.under (𝓞 F) r ∉ S := by
          intro hm
          exact hr (mem_primesOverSet.mpr ⟨_, hm, rfl⟩)
        rw [hπ, ite_eq_right hu]
        simp
    have e : ((w : K) : L) = algebraMap F L (algebraMap (𝓞 F) F s) * ((z : K) : L) := by
      rw [hsF]
      simp [w, πK]
    rw [← e]
    exact hw.algebraMap

end B0198.Moment.Local
