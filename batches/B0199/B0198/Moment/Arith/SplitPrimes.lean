module

public import B0198.Moment.Arith.Frobenius
public import B0198.RamifiedCharacters.Arithmetic.DecompositionRestriction
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IntermediateField IsDedekindDomain
open scoped Pointwise Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem isFrobenius_inv_mul_mem_inertia (p : PrimeIdeal F) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver p.asIdeal] (φ₁ φ₂ : Gal(L/F)) (h₁ : IsFrobenius L p P φ₁)
    (h₂ : IsFrobenius L p P φ₂) : φ₁⁻¹ * φ₂ ∈ P.inertia Gal(L/F) := by
  rw [Ideal.mem_inertia]
  intro x
  set y := (φ₁⁻¹ * φ₂) • x with hy
  have hφy : φ₁ • y = φ₂ • x := by rw [hy, mul_smul, smul_inv_smul]
  set N := Nat.card (𝓞 F ⧸ p.asIdeal) with hN
  have hdiff : y ^ N - x ^ N ∈ P := by
    have h := P.sub_mem (h₂ x) (h₁ y)
    rw [hφy] at h
    convert h using 1
    ring
  have : p.asIdeal.IsMaximal := p.isMaximal
  let := Ideal.Quotient.field p.asIdeal
  have : Finite (𝓞 F ⧸ p.asIdeal) := finite_quotient p
  let := Fintype.ofFinite (𝓞 F ⧸ p.asIdeal)
  obtain ⟨n, hℓ, hcard⟩ := FiniteField.card (𝓞 F ⧸ p.asIdeal) (ringChar (𝓞 F ⧸ p.asIdeal))
  set ℓ := ringChar (𝓞 F ⧸ p.asIdeal) with hℓdef
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hNl : N = ℓ ^ (n : ℕ) := by rw [hN, Nat.card_eq_fintype_card, hcard]
  have hℓF : ((ℓ : ℕ) : 𝓞 F) ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hℓL : ((ℓ : ℕ) : 𝓞 L) ∈ P := by
    have h := (Ideal.mem_of_liesOver P p.asIdeal ((ℓ : ℕ) : 𝓞 F)).mp hℓF
    rwa [map_natCast] at h
  have : CharP (𝓞 L ⧸ P) ℓ := by
    rw [CharP.charP_iff_prime_eq_zero hℓ, ← map_natCast (Ideal.Quotient.mk P),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hℓL
  have hq : (Ideal.Quotient.mk P y - Ideal.Quotient.mk P x) ^ ℓ ^ (n : ℕ) = 0 := by
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, ← map_sub, ← hNl,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hdiff
  have hq' := (pow_eq_zero_iff (pow_ne_zero _ hℓ.ne_zero)).mp hq
  rwa [← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hq'

theorem isFrobenius_smul (p : PrimeIdeal F) (P : Ideal (𝓞 L)) (φ g : Gal(L/F))
    (h : IsFrobenius L p P φ) : IsFrobenius L p (g • P) (g * φ * g⁻¹) := by
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul,
    show g⁻¹ * (g * φ * g⁻¹) = φ * g⁻¹ by group, mul_smul]
  exact h (g⁻¹ • x)

theorem isFrobenius_of_fixingSubgroup (K : IntermediateField F L) [NumberField K]
    (p : PrimeIdeal F) (q : PrimeIdeal K)
    (hN : Nat.card (𝓞 K ⧸ q.asIdeal) = Nat.card (𝓞 F ⧸ p.asIdeal)) (P : Ideal (𝓞 L))
    (φ : Gal(L/K)) (h : IsFrobenius L q P φ) :
    IsFrobenius L p P (K.fixingSubgroupEquiv.symm φ : Gal(L/F)) := by
  intro x
  rw [← hN]
  exact h x

def primeBelow (K : IntermediateField F L) [NumberField K] (q : PrimeIdeal K) : PrimeIdeal F :=
  ⟨q.asIdeal.under (𝓞 F), inferInstance, Ideal.IsIntegral.under_ne_bot _ q.ne_bot⟩

instance liesOver_primeBelow (K : IntermediateField F L) [NumberField K] (q : PrimeIdeal K) :
    q.asIdeal.LiesOver (primeBelow K q).asIdeal :=
  ⟨rfl⟩

theorem primeBelow_eq_of_liesOver (K : IntermediateField F L) [NumberField K]
    (q : PrimeIdeal K) (p : PrimeIdeal F) [q.asIdeal.LiesOver p.asIdeal] :
    primeBelow K q = p :=
  HeightOneSpectrum.ext (Ideal.over_def q.asIdeal p.asIdeal).symm

theorem liesOver_of_primeBelow_eq (K : IntermediateField F L) [NumberField K]
    {q : PrimeIdeal K} {p : PrimeIdeal F} (h : primeBelow K q = p) :
    q.asIdeal.LiesOver p.asIdeal := by
  subst h
  exact ⟨rfl⟩

theorem card_quotient_eq_absNorm {T : Type} [Field T] [NumberField T] (I : Ideal (𝓞 T)) :
    Nat.card (𝓞 T ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

variable (K : IntermediateField F L) [NumberField K] [IsGalois F K]

theorem ncard_primesOver_mul (p : PrimeIdeal F) :
    (p.asIdeal.primesOver (𝓞 K)).ncard *
      (p.asIdeal.ramificationIdxIn (𝓞 K) * p.asIdeal.inertiaDegIn (𝓞 K)) =
        Module.finrank F K := by
  rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 K) Gal(K/F),
    IsGalois.card_aut_eq_finrank]

theorem inertiaDeg_le_finrank (q : PrimeIdeal K) :
    q.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank F K := by
  have h := ncard_primesOver_mul K (primeBelow K q)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg (primeBelow K q).asIdeal q.asIdeal Gal(K/F)] at h
  have hd : 0 < Module.finrank F K := Module.finrank_pos
  set n := ((primeBelow K q).asIdeal.primesOver (𝓞 K)).ncard
  set e := (primeBelow K q).asIdeal.ramificationIdxIn (𝓞 K)
  set f := q.asIdeal.inertiaDeg (𝓞 F)
  have hn : n ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h
    omega
  have he : e ≠ 0 := by
    rintro h0
    rw [h0, zero_mul, mul_zero] at h
    omega
  calc f ≤ e * f := Nat.le_mul_of_pos_left f (Nat.pos_of_ne_zero he)
    _ ≤ n * (e * f) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
    _ = _ := h

omit [IsGalois F K] in
theorem absNorm_eq_pow_inertiaDeg (q : PrimeIdeal K) :
    Ideal.absNorm q.asIdeal =
      Ideal.absNorm (primeBelow K q).asIdeal ^ q.asIdeal.inertiaDeg (𝓞 F) :=
  (Ideal.absNorm_pow_inertiaDeg (primeBelow K q).asIdeal q.asIdeal).symm

theorem card_quotient_eq_of_split (p : PrimeIdeal F) (hs : splitsCompletely K p)
    (q : PrimeIdeal K) [q.asIdeal.LiesOver p.asIdeal] :
    Nat.card (𝓞 K ⧸ q.asIdeal) = Nat.card (𝓞 F ⧸ p.asIdeal) := by
  have h := ncard_primesOver_mul K p
  rw [Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q.asIdeal Gal(K/F),
    show (p.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K from hs] at h
  have hd : 0 < Module.finrank F K := Module.finrank_pos
  have h1 : p.asIdeal.ramificationIdxIn (𝓞 K) * q.asIdeal.inertiaDeg (𝓞 F) = 1 :=
    Nat.eq_of_mul_eq_mul_left hd (h.trans (mul_one _).symm)
  have hf : q.asIdeal.inertiaDeg (𝓞 F) = 1 := (mul_eq_one.mp h1).2
  rw [card_quotient_eq_absNorm, card_quotient_eq_absNorm,
    ← Ideal.absNorm_pow_inertiaDeg p.asIdeal q.asIdeal, hf, pow_one]

theorem eq_one_of_smul_eq_of_split (p : PrimeIdeal F) (hs : splitsCompletely K p)
    (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver p.asIdeal] (σ : Gal(K/F)) (hσ : σ • q = q) :
    σ = 1 := by
  have e := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gal(K/F) q)
  rw [Nat.card_prod, Algebra.IsInvariant.orbit_eq_primesOver (𝓞 F) (𝓞 K) Gal(K/F) p.asIdeal q,
    Nat.card_coe_set_eq, show (p.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K from hs,
    IsGalois.card_aut_eq_finrank] at e
  have hd : 0 < Module.finrank F K := Module.finrank_pos
  have h1 : Nat.card (MulAction.stabilizer Gal(K/F) q) = 1 :=
    Nat.eq_of_mul_eq_mul_left hd (e.trans (mul_one _).symm)
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h1
  have := hsub.elim ⟨σ, hσ⟩ ⟨1, one_smul _ _⟩
  exact congrArg Subtype.val this

theorem decomposition_le_of_split [IsAlgClosure F L] (p : PrimeIdeal F)
    (hs : splitsCompletely K p) : ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup := by
  intro g hg
  obtain ⟨hP, hPl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  set P := primeAbove L p with hPdef
  have hPq : P.LiesOver (P.under (𝓞 K)) := ⟨rfl⟩
  have hqp : (P.under (𝓞 K)).LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P (P.under (𝓞 K)) _
  have hne : P.under (𝓞 K) ≠ ⊥ := by
    intro h0
    apply p.ne_bot
    rw [Ideal.over_def (P.under (𝓞 K)) p.asIdeal, h0]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))
  let q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance, hne⟩
  have hfix : ∀ σ : Gal(K/F), σ • P.under (𝓞 K) = P.under (𝓞 K) →
      ∀ x : K, σ (IntermediateField.inclusion le_rfl x) = IntermediateField.inclusion le_rfl x := by
    intro σ hσ x
    rw [eq_one_of_smul_eq_of_split K p hs (P.under (𝓞 K)) σ hσ]
    rfl
  have hgP : g⁻¹ • P = P := by
    rw [inv_smul_eq_iff]
    exact (MulAction.mem_stabilizer_iff.mp hg).symm
  have hlies : (g⁻¹ • P).LiesOver q.asIdeal := by
    rw [hgP]
    exact hPq
  exact (B0198.RamifiedCharacters.decomposition_restriction F L K K le_rfl q P hP hPq hfix
    g).mp hlies

theorem finite_primeBelow_fibre (p : PrimeIdeal F) :
    {q : PrimeIdeal K | primeBelow K q = p}.Finite ∧
      {q : PrimeIdeal K | primeBelow K q = p}.ncard ≤ Module.finrank F K := by
  rcases Set.eq_empty_or_nonempty {q : PrimeIdeal K | primeBelow K q = p} with he | ⟨q₀, hq₀⟩
  · rw [he]
    simp
  have : q₀.asIdeal.LiesOver p.asIdeal := liesOver_of_primeBelow_eq K hq₀
  have hσ : ∀ q : {q : PrimeIdeal K | primeBelow K q = p},
      ∃ σ : Gal(K/F), σ • q₀.asIdeal = q.1.asIdeal := fun q => by
    have : q.1.asIdeal.LiesOver p.asIdeal := liesOver_of_primeBelow_eq K q.2
    exact Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal q₀.asIdeal q.1.asIdeal Gal(K/F)
  choose σ hσ using hσ
  have inj : Function.Injective σ := fun a b h =>
    Subtype.ext (HeightOneSpectrum.ext (by rw [← hσ a, ← hσ b, h]))
  have : Finite {q : PrimeIdeal K | primeBelow K q = p} := Finite.of_injective σ inj
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_le_card_of_injective σ inj

noncomputable def primesAbove (A : Finset (PrimeIdeal F)) : Finset (PrimeIdeal K) :=
  A.biUnion fun p => (finite_primeBelow_fibre K p).1.toFinset

theorem mem_primesAbove (A : Finset (PrimeIdeal F)) (q : PrimeIdeal K) :
    q ∈ primesAbove K A ↔ primeBelow K q ∈ A := by
  simp only [primesAbove, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun h => ⟨_, h, rfl⟩⟩

theorem card_primesAbove_le (A : Finset (PrimeIdeal F)) :
    (primesAbove K A).card ≤ Module.finrank F K * A.card := by
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
  rw [← Set.ncard_eq_toFinset_card _ (finite_primeBelow_fibre K p).1]
  exact (finite_primeBelow_fibre K p).2

theorem primesAbove_union (A B : Finset (PrimeIdeal F)) :
    primesAbove K (A ∪ B) = primesAbove K A ∪ primesAbove K B := by
  ext q
  simp only [mem_primesAbove, Finset.mem_union]

theorem primesAbove_mono {A B : Finset (PrimeIdeal F)} (h : A ⊆ B) :
    primesAbove K A ⊆ primesAbove K B := fun q hq => by
  rw [mem_primesAbove] at hq ⊢
  exact h hq

end B0198.Moment.Arith
