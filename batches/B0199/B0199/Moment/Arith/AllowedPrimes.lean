module

public import B0199.Moment.Arith.TameRoots
public import B0198.Moment.Arith.SplitPrimes
public import B0198.Arithmetic.SplitReciprocals
public import B0198.Arithmetic.LocalMass
public import B0198.RamifiedCharacters.Core.ReciprocalSums
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField Polynomial
open scoped Pointwise

theorem mem_range_of_pow_card_eq {k E : Type*} [Field k] [Fintype k] [Field E] [Algebra k E]
    (z : E) (hz : z ^ Fintype.card k = z) : z ∈ Set.range (algebraMap k E) := by
  classical
  set n := Fintype.card k with hn
  have h1 : 1 < n := Fintype.one_lt_card
  set f : E[X] := X ^ n - X with hf
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_X h1
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  set U : Finset E := Finset.univ.image (algebraMap k E) with hUdef
  have hU : U.card = n := Finset.card_image_of_injective _ (algebraMap k E).injective
  have hsub : U ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def, hf, eval_sub, eval_pow, eval_X,
      ← map_pow, FiniteField.pow_card, sub_self]
  have hle : f.roots.toFinset.card ≤ U.card :=
    (Multiset.toFinset_card_le _).trans ((card_roots' f).trans (by rw [hdeg, hU]))
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hz' : z ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def, hf, eval_sub, eval_pow, eval_X, hz,
      sub_self]
  rw [← heq] at hz'
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hz'
  exact ⟨c, hc⟩

variable (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]

abbrev muField : IntermediateField F L := adjoin F {x : L | x ^ p = 1}

omit [NumberField F] in
theorem rootSet_eq : (X ^ p - C 1 : F[X]).rootSet L = {x : L | x ^ p = 1} := by
  ext x
  have hne : (X ^ p - C 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero (Fact.out : p.Prime).pos 1
  rw [mem_rootSet, Set.mem_ofPred_eq, and_iff_right hne]
  simp [sub_eq_zero]

variable [IsAlgClosure F L]

instance muField_isSplittingField : IsSplittingField F (muField p F L) (X ^ p - C 1) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  show IsSplittingField F (adjoin F {x : L | x ^ p = 1}) _
  rw [← rootSet_eq p F L]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance muField_finiteDimensional : FiniteDimensional F (muField p F L) :=
  IsSplittingField.finiteDimensional _ (X ^ p - C 1)

instance muField_isGalois : IsGalois F (muField p F L) :=
  IsGalois.of_separable_splitting_field (p := X ^ p - C 1)
    (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) one_ne_zero)

instance muField_numberField : NumberField (muField p F L) :=
  NumberField.of_module_finite F _

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem eq_one_of_fixes_roots (σ : Gal(muField p F L/F))
    (h : ∀ x : muField p F L, x ^ p = 1 → σ x = x) : σ = 1 := by
  have e : (σ : muField p F L →ₐ[F] muField p F L) = AlgHom.id F _ := by
    apply adjoin_algHom_ext F
    intro x hx
    exact h _ (Subtype.ext hx)
  ext x
  exact congrArg Subtype.val (DFunLike.congr_fun e x)

theorem splitsCompletely_muField (q : PrimeIdeal F) (hp : (p : 𝓞 F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) : splitsCompletely (muField p F L) q := by
  classical
  set K := muField p F L with hK
  have hpos := (Fact.out : p.Prime).pos
  have : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨Q, hQm, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) q.asIdeal
  have : Q.IsPrime := hQm.isPrime
  have hpQ : (p : 𝓞 K) ∉ Q := by
    intro h
    apply hp
    rw [Ideal.mem_of_liesOver Q q.asIdeal, map_natCast]
    exact h
  let := Ideal.Quotient.field q.asIdeal
  let := Ideal.Quotient.field Q
  have : Finite (𝓞 F ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ q.asIdeal)
  have hcard : Fintype.card (𝓞 F ⧸ q.asIdeal) = Ideal.absNorm q.asIdeal := by
    rw [← Nat.card_eq_fintype_card, B0198.Moment.Arith.card_quotient_eq_absNorm]
  have hstab : ∀ σ ∈ MulAction.stabilizer Gal(K/F) Q, σ = 1 := by
    intro σ hσ
    apply eq_one_of_fixes_roots p F L σ
    intro x hx
    have hint : IsIntegral ℤ (x : K) := IsIntegral.of_pow hpos (by rw [hx]; exact isIntegral_one)
    let y : 𝓞 K := ⟨x, hint⟩
    have hy : y ^ p = 1 := RingOfIntegers.ext (by exact hx)
    have hσy : (σ • y) ^ p = 1 := by rw [← smul_pow', hy, smul_one]
    have hyN : y ^ Ideal.absNorm q.asIdeal = y := by
      obtain ⟨m, hm⟩ : p ∣ Ideal.absNorm q.asIdeal - 1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr
          (B0198.Moment.absNorm_ne_zero q))).mp hN.symm
      have hN1 : Ideal.absNorm q.asIdeal = p * m + 1 := by
        have := Nat.one_le_iff_ne_zero.mpr (B0198.Moment.absNorm_ne_zero q)
        omega
      rw [hN1, pow_succ, pow_mul, hy, one_pow, one_mul]
    have hrange := mem_range_of_pow_card_eq (k := 𝓞 F ⧸ q.asIdeal) (Ideal.Quotient.mk Q y)
      (by rw [hcard, ← map_pow, hyN])
    obtain ⟨c, hc⟩ := hrange
    have hfix := (Ideal.Quotient.stabilizerHom Q q.asIdeal Gal(K/F) ⟨σ, hσ⟩).commutes c
    rw [hc, Ideal.Quotient.stabilizerHom_apply] at hfix
    have hmem : σ • y - y ∈ Q := Ideal.Quotient.eq.mp hfix
    have e := root_eq_of_sub_mem p Q hpQ y (σ • y) hy hσy hmem
    exact congrArg (fun z : 𝓞 K => (z : K)) e
  have e := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gal(K/F) Q)
  rw [Nat.card_prod, Algebra.IsInvariant.orbit_eq_primesOver (𝓞 F) (𝓞 K) Gal(K/F) q.asIdeal Q,
    Nat.card_coe_set_eq, IsGalois.card_aut_eq_finrank] at e
  have h1 : Nat.card (MulAction.stabilizer Gal(K/F) Q) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hstab a a.2).trans (hstab b b.2).symm)⟩, ⟨1⟩⟩
  rw [h1, mul_one] at e
  exact e

open scoped Classical in
theorem allowed_reciprocals (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 3 ≤ Y →
      ∑ q ∈ primesUpTo F Y with IsAllowed p S q, (primeNorm q)⁻¹ ≤
        Real.log (Real.log Y) / Module.finrank F (muField p F L) + C := by
  classical
  obtain ⟨C, hC, h⟩ := splitReciprocals F (muField p F L)
  refine ⟨C, hC, fun Y hY => ?_⟩
  have h1 := (abs_le.mp (h Y hY)).2
  have hsub : ∑ q ∈ primesUpTo F Y with IsAllowed p S q, (primeNorm q)⁻¹ ≤
      reciprocalSum (K := F) (splitsCompletely (muField p F L)) Y := by
    unfold reciprocalSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, splitsCompletely_muField p F L q (fun h => hq.2.1 (hS q h)) hq.2.2⟩
    · intro q _ _
      exact (inv_pos.mpr (primeNorm_pos q)).le
  linarith

theorem finrank_muField_le : Module.finrank F (muField p F L) ≤ p - 1 := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  have hint : IsIntegral F ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hle : muField p F L ≤ F⟮ζ⟯ := by
    rw [adjoin_le_iff]
    intro x hx
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact pow_mem (mem_adjoin_simple_self F ζ) k
  have : FiniteDimensional F F⟮ζ⟯ := adjoin.finiteDimensional hint
  calc Module.finrank F (muField p F L) ≤ Module.finrank F F⟮ζ⟯ :=
        IntermediateField.finrank_le_of_le_right hle
    _ = (minpoly F ζ).natDegree := adjoin.finrank hint
    _ ≤ (cyclotomic p F).natDegree := by
        apply natDegree_le_of_dvd _ (cyclotomic_ne_zero p F)
        apply minpoly.dvd
        rw [cyclotomic_prime, map_sum]
        simp only [map_pow, aeval_X]
        exact hζ.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
    _ = p - 1 := by rw [natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime)]

theorem one_le_kappa : 1 ≤ kappa p F L := by
  have hd : 0 < Module.finrank F (muField p F L) := Module.finrank_pos
  have hle := finrank_muField_le p F L
  have h1 := (Fact.out : p.Prime).one_le
  unfold kappa
  rw [le_div_iff₀ (by exact_mod_cast hd), one_mul]
  have : ((Module.finrank F (muField p F L) : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  rw [Nat.cast_sub h1, Nat.cast_one] at this
  exact this

end B0199.Moment.Arith
