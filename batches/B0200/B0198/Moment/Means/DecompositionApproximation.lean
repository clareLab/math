module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open NumberField
open scoped Pointwise

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

omit [NumberField K] [NumberField E] in
theorem smul_mem_pow_smul (σ : Gal(E/K)) {I : Ideal (𝓞 E)} {x : 𝓞 E} {n : ℕ}
    (h : x ∈ I ^ n) : σ • x ∈ (σ • I) ^ n := by
  rw [← smul_pow']
  exact Ideal.smul_mem_pointwise_smul σ x _ h

omit [NumberField K] [NumberField E] in
theorem smul_ne_bot (σ : Gal(E/K)) {I : Ideal (𝓞 E)} (h : I ≠ ⊥) : σ • I ≠ ⊥ := by
  intro h'
  apply h
  rw [← inv_smul_smul σ I, h', Ideal.smul_bot]

omit [NumberField K] [NumberField E] in
theorem exists_invariant_product [FiniteDimensional K E] (Q : Ideal (𝓞 E)) (y : 𝓞 E) :
    ∃ s : 𝓞 E, (∀ δ ∈ MulAction.stabilizer Gal(E/K) Q, δ • s = s) ∧
      (∀ I : Ideal (𝓞 E), y ∈ I → s ∈ I) ∧
      (∀ I : Ideal (𝓞 E), (∀ δ ∈ MulAction.stabilizer Gal(E/K) Q, δ • I = I) →
        y - 1 ∈ I → s - 1 ∈ I) ∧
      (Q.IsPrime → y ∉ Q → s ∉ Q) := by
  classical
  let G := MulAction.stabilizer Gal(E/K) Q
  have : Fintype G := Fintype.ofFinite G
  refine ⟨∏ δ : G, (δ : Gal(E/K)) • y, fun δ hδ => ?_, fun I hI => ?_, fun I hI h1 => ?_,
    fun hQ hyQ => ?_⟩
  · rw [Finset.smul_prod']
    simp_rw [← mul_smul]
    exact Equiv.prod_comp (Equiv.mulLeft (⟨δ, hδ⟩ : G)) fun γ : G => (γ : Gal(E/K)) • y
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : G))]
    refine I.mul_mem_right _ ?_
    simpa using hI
  · rw [← Ideal.Quotient.eq, map_prod, map_one]
    refine Finset.prod_eq_one fun γ _ => ?_
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have h := Ideal.smul_mem_pointwise_smul (γ : Gal(E/K)) _ I h1
    rw [hI γ γ.2, smul_sub, smul_one] at h
    exact h
  · intro hmem
    obtain ⟨γ, -, hγ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    have hγQ : (γ : Gal(E/K)) • Q = Q := γ.2
    rw [← hγQ, Ideal.smul_mem_pointwise_smul_iff] at hγ
    exact hyQ hγ

omit [NumberField K] in
theorem exists_invariant_denominator [FiniteDimensional K E] {Q : Ideal (𝓞 E)} [Q.IsPrime]
    (hQ : Q ≠ ⊥) {c : 𝓞 E} (hc : c ≠ 0) :
    ∃ N : ℕ, ∃ s : 𝓞 E, s ∉ Q ∧ (∀ δ ∈ MulAction.stabilizer Gal(E/K) Q, δ • s = s) ∧
      ∀ u ∈ Q ^ N, ∃ y ∈ Q, c * y = s * u := by
  set I := Ideal.span {c} * Q with hIdef
  have hc' : Ideal.span {c} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI : I ≠ ⊥ := mul_ne_zero hc' hQ
  have hQu : ¬IsUnit Q := by
    rw [Ideal.isUnit_iff]
    exact Ideal.IsPrime.ne_top ‹_›
  have hfin : FiniteMultiplicity Q I := FiniteMultiplicity.of_not_isUnit hQu hI
  obtain ⟨J, hIJ, hQJ⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hJ : ¬J ≤ Q := fun h => hQJ (Ideal.dvd_iff_le.mpr h)
  obtain ⟨y, hyJ, hyQ⟩ := IsConcreteLE.not_le_iff_exists.mp hJ
  obtain ⟨s, hsfix, hsI, -, hsQ⟩ := exists_invariant_product (K := K) Q y
  refine ⟨multiplicity Q I, s, hsQ ‹_› hyQ, hsfix, fun u hu => ?_⟩
  have hmem : s * u ∈ I := by
    rw [hIJ, mul_comm s u]
    exact Ideal.mul_mem_mul hu (hsI J hyJ)
  exact Ideal.mem_span_singleton_mul.mp hmem

omit [NumberField K] in
theorem exists_approximation [FiniteDimensional K E] [IsGalois K E] {Q : Ideal (𝓞 E)}
    [Q.IsPrime] (hQ : Q ≠ ⊥) {x : 𝓞 E}
    (hx : ∀ δ ∈ MulAction.stabilizer Gal(E/K) Q, δ • x = x) (N : ℕ) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 E) a - x ∈ Q ^ N := by
  classical
  let G := MulAction.stabilizer Gal(E/K) Q
  let O : Finset (Ideal (𝓞 E)) := Finset.univ.image fun σ : Gal(E/K) => σ • Q
  have hprime : ∀ I ∈ O, Prime (id I) := by
    intro I hI
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hI
    show Prime (σ • Q)
    exact Ideal.prime_of_isPrime (smul_ne_bot σ hQ) inferInstance
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := O) id (fun _ => N)
    hprime (fun I _ J _ hIJ => hIJ) (fun I => if I.1 = Q then 1 else 0)
  have hyQ : y - 1 ∈ Q ^ N := by
    have := hy Q (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩)
    simpa using this
  have hyO : ∀ σ : Gal(E/K), σ • Q ≠ Q → y ∈ (σ • Q) ^ N := by
    intro σ hσ
    have := hy (σ • Q) (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
    simpa [hσ] using this
  obtain ⟨s, hsfix, hsI, hs1, -⟩ := exists_invariant_product (K := K) Q y
  have hQN : ∀ δ ∈ G, δ • Q ^ N = Q ^ N := by
    intro δ hδ
    rw [smul_pow']
    congr 1
  set t := s * x with ht
  have htfix : ∀ δ ∈ G, δ • t = t := by
    intro δ hδ
    rw [ht, smul_mul', hsfix δ hδ, hx δ hδ]
  have htx : t - x ∈ Q ^ N := by
    have : t - x = (s - 1) * x := by rw [ht]; ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (hs1 _ hQN hyQ)
  have htO : ∀ σ : Gal(E/K), σ • Q ≠ Q → t ∈ (σ • Q) ^ N := fun σ hσ =>
    Ideal.mul_mem_right _ _ (hsI _ (hyO σ hσ))
  let f : Gal(E/K) ⧸ G → 𝓞 E := Quotient.lift (s := QuotientGroup.leftRel G)
    (fun σ => σ • t) (fun a b hab => by
      have hab' : a⁻¹ * b ∈ G := QuotientGroup.leftRel_apply.mp hab
      rw [show b = a * (a⁻¹ * b) by group, mul_smul, htfix _ hab'])
  have hf : ∀ σ : Gal(E/K), f (QuotientGroup.mk σ) = σ • t := fun σ => rfl
  have hfτ : ∀ (τ : Gal(E/K)) (c : Gal(E/K) ⧸ G), f (τ • c) = τ • f c := by
    intro τ c
    induction c using QuotientGroup.induction_on with
    | H σ => rw [MulAction.Quotient.smul_mk, hf, hf, smul_eq_mul, mul_smul]
  have : Fintype (Gal(E/K) ⧸ G) := Fintype.ofFinite _
  set a' := ∑ c, f c with ha'
  have hfix : ∀ τ : Gal(E/K), τ • a' = a' := by
    intro τ
    rw [ha', Finset.smul_sum]
    simp_rw [← hfτ]
    exact Equiv.sum_comp (MulAction.toPerm τ : Equiv.Perm (Gal(E/K) ⧸ G)) f
  have hrange : (a' : E) ∈ Set.range (algebraMap K E) :=
    (IsGalois.mem_range_algebraMap_iff_fixed (a' : E)).mpr fun τ =>
      congrArg (fun z : 𝓞 E => (z : E)) (hfix τ)
  obtain ⟨k, hk⟩ := hrange
  have hkint : IsIntegral ℤ k := by
    have h : IsIntegral ℤ (a' : E) := a'.2
    rw [← hk] at h
    exact isIntegral_algebraMap_iff.mp h
  refine ⟨⟨k, hkint⟩, ?_⟩
  have hka : algebraMap (𝓞 K) (𝓞 E) ⟨k, hkint⟩ = a' := RingOfIntegers.ext hk
  rw [hka, ha', ← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), hf,
    one_smul, add_sub_right_comm]
  refine Ideal.add_mem _ htx (Ideal.sum_mem _ fun c hc => ?_)
  induction c using QuotientGroup.induction_on with
  | H σ =>
    rw [hf]
    have hσ : σ⁻¹ • Q ≠ Q := by
      intro h
      apply Finset.ne_of_mem_erase hc
      rw [QuotientGroup.eq, mul_one]
      exact h
    have := smul_mem_pow_smul σ (htO σ⁻¹ hσ)
    rwa [smul_inv_smul] at this

end B0198.Moment.Means
