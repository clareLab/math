module

public import B0178.Statements.Main
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

noncomputable section

namespace B0178

open MvPolynomial

variable {σ : Type}

def IsSolvableIn (F : Set (MvPolynomial σ ℤ)) (K : Type) [CommRing K] : Prop :=
  ∃ x : σ → K, ∀ f ∈ F, aeval x f = 0

def polynomialSpectrum (F : Set (MvPolynomial σ ℤ)) : Set ℕ :=
  {c | ∃ (K : Type) (_ : Field K), ringChar K = c ∧ IsSolvableIn F K}

theorem ringHom_apply_eq_aeval {B : Type} [CommRing B] (φ : MvPolynomial σ ℤ →+* B)
    (f : MvPolynomial σ ℤ) : φ f = aeval (fun i => φ (X i)) f := by
  have h : φ = (aeval fun i => φ (X i)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => by simp)
    exact RingHom.congr_fun
      (RingHom.ext_int (φ.comp C) ((aeval fun i => φ (X i)).toRingHom.comp C)) r
  exact RingHom.congr_fun h f

theorem aeval_map_ringHom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun i => φ (x i)) f = φ (aeval x f) := by
  have := ringHom_apply_eq_aeval (φ.comp (aeval x).toRingHom) f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at this
  exact this.symm

theorem isSolvableIn_of_ringHom {F : Set (MvPolynomial σ ℤ)} {A B : Type} [CommRing A]
    [CommRing B] (φ : A →+* B) (h : IsSolvableIn F A) : IsSolvableIn F B := by
  obtain ⟨x, hx⟩ := h
  exact ⟨fun i => φ (x i), fun f hf => by rw [aeval_map_ringHom, hx f hf, map_zero]⟩

theorem zero_mem_polynomialSpectrum_of_ringHom {F : Set (MvPolynomial σ ℤ)} {A : Type}
    [CommRing A] (π : MvPolynomial σ ℤ →+* A) (hπ : ∀ f ∈ F, π f = 0)
    (h0 : ∀ n : ℤ, n ≠ 0 → (n : A) ≠ 0) : 0 ∈ polynomialSpectrum F := by
  classical
  let S : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  have hdisj : Disjoint ((⊥ : Ideal A) : Set A) S := by
    rw [Set.disjoint_left]
    rintro a ha ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_bot] at ha
    exact h0 n (nonZeroDivisors.ne_zero hn) ha
  obtain ⟨P, hP, -, hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdisj
  have hchar : CharZero (FractionRing (A ⧸ P)) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hne
    have hS : ((n : ℤ) : A) ∈ S :=
      ⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hne), rfl⟩
    have hnotP : ((n : ℤ) : A) ∉ P := fun hm => Set.disjoint_left.1 hPS hm hS
    apply hnotP
    have h2 : ((n : ℕ) : A ⧸ P) = 0 := by
      apply IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P))
      rw [map_natCast, map_zero]
      exact hn
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h2
  let ψ : MvPolynomial σ ℤ →+* FractionRing (A ⧸ P) :=
    ((algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P)).comp π
  refine ⟨FractionRing (A ⧸ P), inferInstance, ringChar.eq_zero, fun i => ψ (X i),
    fun f hf => ?_⟩
  rw [← ringHom_apply_eq_aeval ψ f]
  simp only [ψ, RingHom.comp_apply]
  rw [hπ f hf, map_zero, map_zero]

theorem polynomialSpectrum_finite (F : Set (MvPolynomial σ ℤ)) (h : 0 ∉ polynomialSpectrum F) :
    (polynomialSpectrum F).Finite := by
  classical
  by_cases h0 : ∃ n : ℤ, n ≠ 0 ∧ (n : MvPolynomial σ ℤ) ∈ Ideal.span F
  · obtain ⟨n, hn', hn⟩ := h0
    refine (Nat.divisors n.natAbs).finite_toSet.subset ?_
    rintro c ⟨K, _, rfl, x, hx⟩
    have hker : Ideal.span F ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.2 fun f hf => by
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact hx f hf
    have hnK : (n : K) = 0 := by
      have := hker hn
      rw [RingHom.mem_ker] at this
      simpa using this
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.2 hn'⟩
    have := (CharP.intCast_eq_zero_iff K (ringChar K) n).1 hnK
    exact Int.natCast_dvd.1 this
  · exfalso
    push Not at h0
    refine h (zero_mem_polynomialSpectrum_of_ringHom (Ideal.Quotient.mk (Ideal.span F))
      (fun f hf => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)) fun n hn hn0 => ?_)
    rw [← map_intCast (Ideal.Quotient.mk (Ideal.span F)), Ideal.Quotient.eq_zero_iff_mem] at hn0
    exact h0 n hn hn0

theorem map_intCast_apply_eq_aeval {k B : Type} [CommRing k] [CommRing B]
    (φ : MvPolynomial σ k →+* B) (f : MvPolynomial σ ℤ) :
    φ (MvPolynomial.map (Int.castRingHom k) f) = aeval (fun i => φ (X i)) f := by
  have := ringHom_apply_eq_aeval (φ.comp (MvPolynomial.map (Int.castRingHom k))) f
  simpa using this

theorem exists_finite_solution_of_algebra [Finite σ] {F : Set (MvPolynomial σ ℤ)} {k K : Type}
    [Field k] [Field K] [Algebra k K] (h : IsSolvableIn F K) :
    ∃ (S : Type) (_ : Field S) (_ : Algebra k S) (_ : Module.Finite k S) (y : σ → S),
      ∀ f ∈ F, aeval y f = 0 := by
  obtain ⟨x, hx⟩ := h
  let J : Ideal (MvPolynomial σ k) := Ideal.span (MvPolynomial.map (Int.castRingHom k) '' F)
  have hJ : J ≠ ⊤ := by
    intro hJ
    let ev : MvPolynomial σ k →+* K := (aeval x).toRingHom
    have hle : J ≤ RingHom.ker ev := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_intCast_apply_eq_aeval]
      simpa [ev] using hx f hf
    have h1 := hle (hJ ▸ Submodule.mem_top : (1 : MvPolynomial σ k) ∈ J)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hJ
  let _ := Ideal.Quotient.field 𝔪
  refine ⟨MvPolynomial σ k ⧸ 𝔪, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing k _, fun i => Ideal.Quotient.mk 𝔪 (X i),
    fun f hf => ?_⟩
  rw [← map_intCast_apply_eq_aeval, Ideal.Quotient.eq_zero_iff_mem]
  exact hJ𝔪 (Ideal.subset_span ⟨f, hf, rfl⟩)

theorem exists_finite_solution [Finite σ] {F : Set (MvPolynomial σ ℤ)}
    (h : 0 ∈ polynomialSpectrum F) :
    ∃ (S : Type) (_ : Field S) (_ : Algebra ℚ S) (_ : Module.Finite ℚ S) (y : σ → S),
      ∀ f ∈ F, aeval y f = 0 := by
  obtain ⟨K, _, hK, hx⟩ := h
  have : CharP K 0 := hK ▸ ringChar.charP K
  have : CharZero K := CharP.charP_to_charZero K
  exact exists_finite_solution_of_algebra (k := ℚ) hx

theorem isSolvableIn_algebraicClosure [Finite σ] {F : Set (MvPolynomial σ ℤ)} {k K : Type}
    [Field k] [Field K] [Algebra k K] (h : IsSolvableIn F K) :
    IsSolvableIn F (AlgebraicClosure k) := by
  obtain ⟨S, _, _, _, y, hy⟩ := exists_finite_solution_of_algebra (k := k) h
  have : Algebra.IsAlgebraic k S := Algebra.IsAlgebraic.of_finite k S
  exact isSolvableIn_of_ringHom (IsAlgClosed.lift (M := AlgebraicClosure k) (R := k) (S := S))
    ⟨y, hy⟩

theorem zero_mem_polynomialSpectrum_iff [Finite σ] (F : Set (MvPolynomial σ ℤ)) :
    0 ∈ polynomialSpectrum F ↔ IsSolvableIn F (AlgebraicClosure ℚ) := by
  constructor
  · rintro ⟨K, _, hK, hx⟩
    have : CharP K 0 := hK ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact isSolvableIn_algebraicClosure (k := ℚ) hx
  · intro h
    have : CharZero (AlgebraicClosure ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    exact ⟨AlgebraicClosure ℚ, inferInstance, ringChar.eq_zero, h⟩

theorem prime_mem_polynomialSpectrum_iff [Finite σ] (F : Set (MvPolynomial σ ℤ)) (p : ℕ)
    [Fact p.Prime] :
    p ∈ polynomialSpectrum F ↔ IsSolvableIn F (AlgebraicClosure (ZMod p)) := by
  constructor
  · rintro ⟨K, _, hK, hx⟩
    have : CharP K p := hK ▸ ringChar.charP K
    let _ := ZMod.algebra K p
    exact isSolvableIn_algebraicClosure (k := ZMod p) hx
  · intro h
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, ringChar.eq _ p, h⟩

theorem exists_ne_zero_forall_prime_mem_polynomialSpectrum [Fintype σ]
    {F : Set (MvPolynomial σ ℤ)} {S : Type}
    [Field S] [Algebra ℚ S] (y : σ → S) (hy : ∀ i, IsAlgebraic ℤ (y i))
    (hF : ∀ f ∈ F, aeval y f = 0) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ D.natAbs → p ∈ polynomialSpectrum F := by
  classical
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap ℚ S).injective
  choose d hd0 hdi using fun i => (hy i).exists_integral_multiple
  set D : ℤ := ∏ i, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd0 i
  have hDS : (D : S) ≠ 0 := Int.cast_ne_zero.2 hD
  have hint_cast : ∀ z : ℤ, IsIntegral ℤ (z : S) := fun z => by
    have := isIntegral_algebraMap (R := ℤ) (A := S) (x := z)
    rwa [algebraMap_int_eq, eq_intCast] at this
  refine ⟨D, hD, fun p hp hpD => ?_⟩
  let T : Subalgebra ℤ S := Algebra.adjoin ℤ (insert ((D : S)⁻¹) (Set.range y))
  have hint : ∀ r ∈ T, ∃ k : ℕ, IsIntegral ℤ ((D : S) ^ k * r) := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with rfl | ⟨i, rfl⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hDS]; exact isIntegral_one⟩
      · refine ⟨1, ?_⟩
        have hsplit : (D : S) ^ 1 * y i =
            ((∏ j ∈ Finset.univ.erase i, d j : ℤ) : S) * (d i • y i) := by
          rw [pow_one, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul,
            Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        rw [hsplit]
        exact (hint_cast _).mul (hdi i)
    | algebraMap z => exact ⟨0, by rw [pow_zero, one_mul]; exact isIntegral_algebraMap⟩
    | add r s _ _ hr hs =>
      obtain ⟨k, hk⟩ := hr
      obtain ⟨l, hl⟩ := hs
      refine ⟨k + l, ?_⟩
      have : (D : S) ^ (k + l) * (r + s) =
          (D : S) ^ l * ((D : S) ^ k * r) + (D : S) ^ k * ((D : S) ^ l * s) := by ring
      rw [this]
      exact (((hint_cast D).pow l).mul hk).add (((hint_cast D).pow k).mul hl)
    | mul r s _ _ hr hs =>
      obtain ⟨k, hk⟩ := hr
      obtain ⟨l, hl⟩ := hs
      refine ⟨k + l, ?_⟩
      have : (D : S) ^ (k + l) * (r * s) = ((D : S) ^ k * r) * ((D : S) ^ l * s) := by ring
      rw [this]
      exact hk.mul hl
  have hpu : ¬ IsUnit (p : T) := by
    rintro ⟨u, hu⟩
    obtain ⟨k, hk⟩ := hint _ ((u⁻¹ : Tˣ) : T).2
    have hinv : (((u⁻¹ : Tˣ) : T) : S) = (p : S)⁻¹ := by
      have h1 : (((u⁻¹ : Tˣ) : T) : S) * (((u : Tˣ) : T) : S) = 1 := by
        rw [← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
      rw [hu] at h1
      exact eq_inv_of_mul_eq_one_left (by simpa using h1)
    rw [hinv] at hk
    have hq : IsIntegral ℤ ((D : ℚ) ^ k / p) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ S) (algebraMap ℚ S).injective]
      convert hk using 1
      simp [div_eq_mul_inv]
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hmD : m * p = D ^ k := by
      have : (m : ℚ) * p = (D : ℚ) ^ k := by
        rw [← eq_div_iff hpQ]
        simpa using hm
      exact_mod_cast this
    apply hpD
    have : p ∣ D.natAbs ^ k := ⟨m.natAbs, by
      rw [← Int.natAbs_pow, ← hmD, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
    exact hp.dvd_of_dvd_pow this
  obtain ⟨𝔫, h𝔫, hp𝔫⟩ := Ideal.exists_le_maximal (Ideal.span {(p : T)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact hpu)
  let _ := Ideal.Quotient.field 𝔫
  have hpk : ((p : ℕ) : T ⧸ 𝔫) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔫), Ideal.Quotient.eq_zero_iff_mem]
    exact hp𝔫 (Ideal.mem_span_singleton_self _)
  have : CharP (T ⧸ 𝔫) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  refine ⟨T ⧸ 𝔫, inferInstance, ringChar.eq _ p, ?_⟩
  refine isSolvableIn_of_ringHom (Ideal.Quotient.mk 𝔫)
    ⟨fun i => ⟨y i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩, fun f hf => ?_⟩
  apply Subtype.val_injective
  have := aeval_map_ringHom (T.val : T →+* S)
    (fun i => ⟨y i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩) f
  simp only [AlgHom.coe_toRingHom, Subalgebra.coe_val] at this
  rw [ZeroMemClass.coe_zero, ← this]
  exact hF f hf

theorem primes_diff_polynomialSpectrum_finite [Finite σ] (F : Set (MvPolynomial σ ℤ))
    (h : 0 ∈ polynomialSpectrum F) : (primes \ polynomialSpectrum F).Finite := by
  obtain ⟨S, _, _, _, y, hy⟩ := exists_finite_solution h
  have := Fintype.ofFinite σ
  obtain ⟨D, hD, hDp⟩ := exists_ne_zero_forall_prime_mem_polynomialSpectrum y
    (fun i => (IsFractionRing.isAlgebraic_iff ℤ ℚ S).2 (IsAlgebraic.of_finite ℚ (y i))) hy
  refine (Nat.divisors D.natAbs).finite_toSet.subset ?_
  rintro p ⟨hp, hpS⟩
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨by_contra fun hpD => hpS (hDp p hp hpD), Int.natAbs_ne_zero.2 hD⟩

theorem polynomialSpectrum_subset (F : Set (MvPolynomial σ ℤ)) :
    polynomialSpectrum F ⊆ insert 0 primes := by
  rintro c ⟨K, _, rfl, -⟩
  rcases CharP.char_is_prime_or_zero K (ringChar K) with h | h
  · exact Or.inr h
  · exact Or.inl h

end B0178
