module

public import B0199.Cohomology.DualDimension
public import B0199.Galois.Decomposition

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

theorem le_of_forall_pow_le {x K C : ℕ} (h : ∀ t : ℕ, x ^ t ≤ C * K ^ t) : x ≤ K := by
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have := h (C + 1)
    rw [hK, zero_pow (by omega), mul_zero] at this
    exact absurd this (Nat.not_le.mpr (pow_pos (by omega) _))
  have hr : (1 : ℝ) < (x : ℝ) / K := by
    rw [one_lt_div (by exact_mod_cast hK)]
    exact_mod_cast hlt
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (C : ℝ) hr
  have h1 : ((x ^ t : ℕ) : ℝ) ≤ ((C * K ^ t : ℕ) : ℝ) := by exact_mod_cast h t
  push_cast at h1
  have hKt : (0 : ℝ) < (K : ℝ) ^ t := by positivity
  rw [div_pow, lt_div_iff₀ hKt] at ht
  linarith

theorem finiteDimensional_of_forall_finrank_le {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] (U : Submodule K V) (d : ℕ)
    (h : ∀ W : Submodule K V, W ≤ U → FiniteDimensional K W → Module.finrank K W ≤ d) :
    FiniteDimensional K U := by
  classical
  by_contra hfd
  let B := Module.Basis.ofVectorSpace K U
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex K U) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex K U)
    exact hfd (Module.Finite.of_basis B)
  let f : Fin (d + 1) ↪ Module.Basis.ofVectorSpaceIndex K U :=
    (⟨Fin.val, Fin.val_injective⟩ : Fin (d + 1) ↪ ℕ).trans (Infinite.natEmbedding _)
  let v : Fin (d + 1) → V := fun k => (B (f k) : V)
  have hv : LinearIndependent K v :=
    (B.linearIndependent.comp f f.injective).map' U.subtype (Submodule.ker_subtype U)
  have hle : Submodule.span K (Set.range v) ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (B (f k)).2
  have hW := h _ hle (FiniteDimensional.span_of_finite K (Set.finite_range v))
  rw [finrank_span_eq_card hv, Fintype.card_fin] at hW
  omega

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}

section Global

variable {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)
  [NumberField F] {S : Finset (PrimeIdeal F)}
  {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}

theorem finiteDimensional_rationalSelmer [CompactSpace Gal(L/F)]
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hR : ∀ q ∉ S, R (.inl q) = ⊥) (hinv : ∀ x, (∀ g, σ.toFun g x = x) → x = 0)
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) :
    FiniteDimensional ℚ_[p] (rationalSelmer σ R) := by
  classical
  set E := Nat.card (levelSelmer hσ S R 1)
  have hE : E < p ^ E := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  obtain ⟨M, hM⟩ := card_levelSelmer_le_iterate hσ hun hfin (N := 1) (l₀ := 0) (E := E)
    Nat.one_pos fun n h _ => by
      have := (hfin 1).to_subtype
      refine le_trans ?_ hE.le
      refine Nat.card_mono (hfin 1) ?_
      rintro _ ⟨c, hc, rfl⟩
      exact castH1_mem_levelSelmer hσ h hc
  refine finiteDimensional_of_forall_finrank_le _ E fun W hW hfd => ?_
  obtain ⟨b, hb⟩ := exists_card_levelSelmer_ge_of_le hσ hun hR hinv W hW hfin
  set k := Module.finrank ℚ_[p] W
  have hpow : p ^ k ≤ p ^ E := by
    refine le_of_forall_pow_le (C := M * (p ^ E) ^ b) fun t => ?_
    have h1 := hb (b + t) (by omega)
    have h2 := hM (b + t)
    rw [Nat.div_one, show b + t - b = t by omega] at *
    calc (p ^ k) ^ t = p ^ (t * k) := by rw [← pow_mul, mul_comm]
      _ ≤ Nat.card (levelSelmer hσ S R (b + t)) := h1
      _ ≤ M * p ^ ((b + t) * E) := h2
      _ = M * (p ^ E) ^ b * (p ^ E) ^ t := by
          rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← mul_add, mul_comm E]
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hpow

end Global

section Ideals

variable [NumberField F]

theorem maxPowDividing_span_pow (q : PrimeIdeal F) (k : ℕ) :
    q.maxPowDividing (Ideal.span {(p : 𝓞 F) ^ k}) = q.asIdeal ^ (k *
      Multiset.count q.asIdeal (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {(p : 𝓞 F)}))) := by
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hp0
  rw [← Ideal.span_singleton_pow,
    IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count _ (pow_ne_zero _ hI),
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]

omit [Fact p.Prime] in
theorem count_normalizedFactors_eq_zero {q : PrimeIdeal F} (hq : (p : 𝓞 F) ∉ q.asIdeal) :
    Multiset.count q.asIdeal (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(p : 𝓞 F)})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  apply hq
  have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff] at hdvd
  exact hdvd

end Ideals

section Local

variable {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)
  [NumberField F] [IsAlgClosure F L]

include hσ hτ hP

theorem card_localH1_eq (hLE : LocalEulerCharacteristicFormula) (n : ℕ) (q : PrimeIdeal F) :
    Nat.card ((levelModule σ hσ n).H1 (decomposition L (.inl q))) =
      Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inl q))) *
        Nat.card ((levelModule τ hτ n).invariants (decomposition L (.inl q))) *
        Ideal.absNorm (q.maxPowDividing
          (Ideal.span {(Nat.card (levelModule σ hσ n).M : 𝓞 F)})) :=
  hLE p F L n _ _ (levelPairing hσ hτ hP n) (levelPairing_smul hσ hτ hP n)
    (levelPairing_left_perfect hσ hτ hP n) (levelPairing_right_perfect hσ hτ hP n) q

theorem card_localH1_le (hLE : LocalEulerCharacteristicFormula) (q : PrimeIdeal F)
    (hinvσ : ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hinvτ : ∀ x, (∀ g : decomposition L (.inl q), τ.toFun g x = x) → x = 0) :
    ∃ A : ℕ, ∀ n, Nat.card ((levelModule σ hσ n).H1 (decomposition L (.inl q))) ≤
      A * (Ideal.absNorm q.asIdeal ^ (m * Multiset.count q.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 F)})))) ^ n := by
  obtain ⟨c, hc⟩ := exists_card_invariants_le hσ _ hinvσ
  obtain ⟨c', hc'⟩ := exists_card_invariants_le hτ _ hinvτ
  refine ⟨p ^ (c * m) * p ^ (c' * m), fun n => ?_⟩
  rw [card_localH1_eq hσ hτ hP hLE n q, card_levelModule, Nat.cast_pow, maxPowDividing_span_pow,
    map_pow, ← pow_mul, mul_comm (m * _) n, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hc n) (hc' n)) le_rfl

theorem finite_localH1 (hLE : LocalEulerCharacteristicFormula) (n : ℕ) (q : PrimeIdeal F) :
    Finite ((levelModule σ hσ n).H1 (decomposition L (.inl q))) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_localH1_eq hσ hτ hP hLE n q]
  refine Nat.mul_ne_zero (Nat.mul_ne_zero
    (Nat.one_le_iff_ne_zero.mp (one_le_card_invariants hσ n _))
    (Nat.one_le_iff_ne_zero.mp (one_le_card_invariants hτ n _))) ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff, IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
  exact pow_ne_zero _ q.ne_bot

theorem finrank_le_of_localH1 (hLE : LocalEulerCharacteristicFormula) (q : PrimeIdeal F)
    (hinvσ : ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hinvτ : ∀ x, (∀ g : decomposition L (.inl q), τ.toFun g x = x) → x = 0)
    (W : Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L (.inl q)))))
    [FiniteDimensional ℚ_[p] W] :
    p ^ Module.finrank ℚ_[p] W ≤ (Ideal.absNorm q.asIdeal ^ (m * Multiset.count q.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 F)})))) := by
  have := compactSpace_decomposition (L := L) (.inl q)
  obtain ⟨A, hA⟩ := card_localH1_le hσ hτ hP hLE q hinvσ hinvτ
  obtain ⟨b, hb⟩ := exists_card_propagated_ge hσ _ hinvσ W
  set K := Ideal.absNorm q.asIdeal ^ (m * Multiset.count q.asIdeal
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 F)})))
  refine le_of_forall_pow_le (C := A * K ^ b) fun t => ?_
  have := finite_localH1 hσ hτ hP hLE (b + t) q
  calc (p ^ Module.finrank ℚ_[p] W) ^ t = p ^ ((b + t - b) * Module.finrank ℚ_[p] W) := by
        rw [show b + t - b = t by omega, ← pow_mul, mul_comm]
    _ ≤ Nat.card (propagated hσ (b + t) _ W) := hb (b + t) (by omega)
    _ ≤ Nat.card ((levelModule σ hσ (b + t)).H1 (decomposition L (.inl q))) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ ≤ A * K ^ (b + t) := hA _
    _ = A * K ^ b * K ^ t := by rw [pow_add, mul_assoc]

theorem finiteDimensional_localH1 (hLE : LocalEulerCharacteristicFormula) (q : PrimeIdeal F)
    (hinvσ : ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hinvτ : ∀ x, (∀ g : decomposition L (.inl q), τ.toFun g x = x) → x = 0)
    (W : Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L (.inl q))))) :
    FiniteDimensional ℚ_[p] W := by
  set K := Ideal.absNorm q.asIdeal ^ (m * Multiset.count q.asIdeal
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 F)})))
  refine finiteDimensional_of_forall_finrank_le W K fun W' _ hfd => ?_
  have h := finrank_le_of_localH1 hσ hτ hP hLE q hinvσ hinvτ W'
  exact ((Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le h).le

theorem localH1_eq_zero (hLE : LocalEulerCharacteristicFormula) {q : PrimeIdeal F}
    (hq : (p : 𝓞 F) ∉ q.asIdeal)
    (hinvσ : ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hinvτ : ∀ x, (∀ g : decomposition L (.inl q), τ.toFun g x = x) → x = 0)
    (z : cocyclesP p (σ.restrictTo (decomposition L (.inl q)))) :
    (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inl q)))) = 0 := by
  set W := Submodule.span ℚ_[p] {(Submodule.Quotient.mk z :
    H1P p (σ.restrictTo (decomposition L (.inl q))))}
  have h := finrank_le_of_localH1 hσ hτ hP hLE q hinvσ hinvτ W
  rw [count_normalizedFactors_eq_zero hq, mul_zero, pow_zero] at h
  have h0 : Module.finrank ℚ_[p] W = 0 := by
    by_contra hne
    exact absurd h (not_le.mpr (Nat.one_lt_pow hne (Fact.out : p.Prime).one_lt))
  rw [Submodule.finrank_eq_zero, Submodule.span_singleton_eq_bot] at h0
  exact h0

theorem exists_pow_nsmul_localH1_eq_zero (hLE : LocalEulerCharacteristicFormula)
    {q : PrimeIdeal F} (hq : (p : 𝓞 F) ∉ q.asIdeal)
    (hinvσ : ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hinvτ : ∀ x, (∀ g : decomposition L (.inl q), τ.toFun g x = x) → x = 0) :
    ∃ κ : ℕ, ∀ n, ∀ c : (levelModule σ hσ n).H1 (decomposition L (.inl q)), p ^ κ • c = 0 := by
  obtain ⟨A, hA⟩ := card_localH1_le hσ hτ hP hLE q hinvσ hinvτ
  refine ⟨A, fun n c => ?_⟩
  have := finite_localH1 hσ hτ hP hLE n q
  have hbd : Nat.card ((levelModule σ hσ n).H1 (decomposition L (.inl q))) ≤ A := by
    have := hA n
    rwa [count_normalizedFactors_eq_zero hq, mul_zero, pow_zero, one_pow, mul_one] at this
  have hpn : p ^ n • c = 0 := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [← QuotientAddGroup.mk_nsmul]
    have : p ^ n • u = 0 := Subtype.ext (funext fun g => by
      change p ^ n • u.1 g = 0
      exact pow_nsmul_level hσ _)
    rw [this, QuotientAddGroup.mk_zero]
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (addOrderOf_dvd_of_nsmul_eq_zero hpn)
  have hle : p ^ j ≤ A := by
    rw [← hjo]
    exact (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard c)).trans hbd
  have hjA : j ≤ A := by
    by_contra h
    push Not at h
    have := Nat.lt_pow_self (n := j) (Fact.out : p.Prime).one_lt
    omega
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hjo]
  exact Nat.pow_dvd_pow p hjA

end Local

end B0199.Cyclic
