module

public import B0198.Moment.Arith.Conditions
public import B0198.Moment.Arith.Frobenius
public import B0198.Arithmetic.UniformRaySums
public import B0198.Arithmetic.HilbertReciprocity
public import B0198.RamifiedCharacters.Arithmetic.RestrictedKummer
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {T : Type} [Field T] [NumberField T]

open scoped Classical in
noncomputable def principalRayCharacter (m : IntegralIdeal T) : RayCharacter T where
  modulus := m
  value :=
    { toFun := fun I => if I ≠ 0 ∧ IsCoprime I m.val then 1 else 0
      map_zero' := by simp
      map_one' := by simp [Ideal.isCoprime_iff_sup_eq]
      map_mul' := fun I J => by
        have h : (I * J ≠ 0 ∧ IsCoprime (I * J) m.val) ↔
            (I ≠ 0 ∧ IsCoprime I m.val) ∧ (J ≠ 0 ∧ IsCoprime J m.val) := by
          rw [mul_ne_zero_iff, IsCoprime.mul_left_iff]
          tauto
        by_cases hI : I ≠ 0 ∧ IsCoprime I m.val
        · by_cases hJ : J ≠ 0 ∧ IsCoprime J m.val
          · rw [ite_eq_left (h.mpr ⟨hI, hJ⟩), ite_eq_left hI, ite_eq_left hJ, one_mul]
          · rw [ite_eq_right (fun h' => hJ (h.mp h').2), ite_eq_right hJ, mul_zero]
        · rw [ite_eq_right (fun h' => hI (h.mp h').1), ite_eq_right hI, zero_mul] }
  norm_eq := fun I hI => by
    change ‖(if (I : Ideal (𝓞 T)) ≠ 0 ∧ IsCoprime (I : Ideal (𝓞 T)) m.val then (1 : ℂ)
      else 0)‖ = 1
    rw [ite_eq_left ⟨nonZeroDivisors.coe_ne_zero I, hI⟩, norm_one]
  vanishes := fun I hI => by
    change (if (I : Ideal (𝓞 T)) ≠ 0 ∧ IsCoprime (I : Ideal (𝓞 T)) m.val then (1 : ℂ)
      else 0) = 0
    rw [ite_eq_right (fun h => hI h.2)]
  principal := fun x hx hm _ => by
    change (if Ideal.span {x} ≠ 0 ∧ IsCoprime (Ideal.span {x}) m.val then (1 : ℂ)
      else 0) = 1
    refine ite_eq_left ⟨?_, ?_⟩
    · rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hx
    · rw [Ideal.isCoprime_iff_exists]
      refine ⟨x, Ideal.mem_span_singleton_self x, 1 - x, ?_, by ring⟩
      rw [← neg_sub]
      exact neg_mem hm

theorem rayModulus_ne_zero (Z : Finset (PrimeIdeal T)) : rayModulus Z ≠ 0 := by
  unfold rayModulus
  rw [Finset.prod_ne_zero_iff]
  intro p _
  exact pow_ne_zero _ p.ne_bot

noncomputable def rayIdeal (Z : Finset (PrimeIdeal T)) : IntegralIdeal T :=
  ⟨rayModulus Z, mem_nonZeroDivisors_of_ne_zero (rayModulus_ne_zero Z)⟩

theorem isCoprime_rayModulus {p : PrimeIdeal T} {Z : Finset (PrimeIdeal T)} (hp : p ∉ Z) :
    IsCoprime p.asIdeal (rayModulus Z) := by
  unfold rayModulus
  refine IsCoprime.prod_right fun q hq => IsCoprime.pow_right ?_
  have hne : p.asIdeal ≠ q.asIdeal := fun h => hp (by rw [HeightOneSpectrum.ext h]; exact hq)
  exact Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal hne)

theorem not_mem_of_isCoprime {q : PrimeIdeal T} {Z : Finset (PrimeIdeal T)}
    (h : IsCoprime q.asIdeal (rayModulus Z)) : q ∉ Z := by
  intro hq
  have hle : rayModulus Z ≤ q.asIdeal := by
    unfold rayModulus
    exact (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hq)).trans (Ideal.pow_le_self (by omega))
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at h
  exact q.isPrime.ne_top h

open scoped Classical in
theorem exists_rayCharacter (a : Tˣ) (Z : Finset (PrimeIdeal T))
    (hZ : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z)
    (ha : ∀ p : PrimeIdeal T, p ∉ Z → Even (ord p a)) :
    ∃ χ : RayCharacter T, χ.Quadratic ∧ χ.modulus.val = rayModulus Z ∧
      ∀ p : PrimeIdeal T, p ∉ Z → χ.value p.asIdeal =
        if IsSquare (algebraMap T (p.adicCompletion T) a) then 1 else -1 := by
  by_cases hsq : IsSquare (a : T)
  · refine ⟨principalRayCharacter (rayIdeal Z), fun I hI => ?_, rfl, fun p hp => ?_⟩
    · change (if (I : Ideal (𝓞 T)) ≠ 0 ∧ IsCoprime (I : Ideal (𝓞 T)) (rayIdeal Z).val
        then (1 : ℂ) else 0) ^ 2 = 1
      rw [ite_eq_left ⟨nonZeroDivisors.coe_ne_zero I, hI⟩, one_pow]
    · obtain ⟨t, ht⟩ := hsq
      have hloc : IsSquare (algebraMap T (p.adicCompletion T) a) :=
        ⟨algebraMap T _ t, by rw [ht, map_mul]⟩
      rw [ite_eq_left hloc]
      change (if p.asIdeal ≠ 0 ∧ IsCoprime p.asIdeal (rayModulus Z) then (1 : ℂ) else 0) = 1
      exact ite_eq_left ⟨p.ne_bot, isCoprime_rayModulus hp⟩
  · have hS : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ Z := by
      rintro p (h | h)
      · exact hZ p h
      · by_contra hp
        exact h (ha p hp)
    obtain ⟨χ, -, hq, hm, hv⟩ := quadraticRayCharacter T a hsq Z hS
    refine ⟨χ, hq, hm, fun p hp => ?_⟩
    rw [hv p hp]
    by_cases h : IsSquare (algebraMap T (p.adicCompletion T) a)
    · rw [ite_eq_left h, ite_eq_right (show ¬ nonsplit a (.inl p) from fun hn => hn h)]
    · rw [ite_eq_right h, ite_eq_left (show nonsplit a (.inl p) from h)]

theorem exists_kummer {L : Type} [Field L] [Algebra T L] [IsAlgClosure T L]
    (Z : Finset (PrimeIdeal T)) (hZ : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z)
    (ψ : Gal(L/T) →* ℤˣ) (hψ : Continuous ψ)
    (hun : ∀ p : PrimeIdeal T, p ∉ Z → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
      ∀ g ∈ P.inertia Gal(L/T), ψ g = 1) :
    ∃ (a : Tˣ) (z : L), (∀ p, p ∉ Z → Even (ord p a)) ∧ z ^ 2 = algebraMap T L a ∧
      ∀ g : Gal(L/T), g z = z ↔ ψ g = 1 := by
  classical
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hodd : ∀ p : PrimeIdeal T, p ∉ Z → (2 : 𝓞 T) ∉ p.asIdeal := fun p hp h => hp (hZ p h)
  obtain ⟨e, he⟩ := B0198.RamifiedCharacters.restricted_kummer T L Z
    (fun p => primeAbove L p) hodd (fun p => B0198.RamifiedCharacters.primeAbove_spec p)
  let f : Gal(L/T) → ZMod 2 := fun g => if ψ g = 1 then 0 else 1
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hf0 : ∀ g, f g = 0 ↔ ψ g = 1 := fun g => by
    simp only [f]
    split_ifs with h <;> simp [h]
  have hpm : ∀ g, ψ g = 1 ∨ ψ g = -1 := fun g => Int.units_eq_one_or (ψ g)
  have hfc : Continuous f :=
    (continuous_of_discreteTopology (f := fun x : ℤˣ => if x = 1 then (0 : ZMod 2) else 1)).comp
      hψ
  have hfa : ∀ g h, f (g * h) = f g + f h := by
    intro g h
    simp only [f, map_mul]
    rcases hpm g with hg | hg <;> rcases hpm h with hh | hh <;> simp [hg, hh, hne]
    decide
  have hfv : ∀ g ∈ B0198.RamifiedCharacters.absoluteInertia Z (fun p => primeAbove L p),
      f g = 0 := by
    rintro g ⟨p, hp, hg⟩
    rw [hf0]
    exact hun p hp _ (B0198.RamifiedCharacters.primeAbove_spec p).1
      (B0198.RamifiedCharacters.primeAbove_spec p).2 g hg
  let χ : B0198.RamifiedCharacters.binaryCharacters
      (B0198.RamifiedCharacters.absoluteInertia Z (fun p => primeAbove L p)) :=
    ⟨f, hfc, hfa, hfv⟩
  obtain ⟨x, hx, hxo⟩ := (e χ).2
  obtain ⟨z, hz, hzg⟩ := (he χ x).mp hx.symm
  exact ⟨x, z, fun p hp => even_iff_two_dvd.mpr (by exact_mod_cast hxo p hp), hz,
    fun g => (hzg g).trans (hf0 g)⟩

omit [NumberField T] in
theorem galois_sqrt_sign {L : Type} [Field L] [Algebra T L] (g : Gal(L/T)) (a : Tˣ) (z : L)
    (hz : z ^ 2 = algebraMap T L a) : g z = z ∨ g z = -z := by
  have h : (g z) ^ 2 = z ^ 2 := by rw [← map_pow, hz, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem neg_ne_self_of_ne_zero {L : Type} [Field L] [CharZero L] {x : L} (hx : x ≠ 0) :
    -x ≠ x := by
  intro h
  apply hx
  have h2 : (2 : L) * x = 0 := by linear_combination -h
  simpa using h2

theorem fix_mul_iff {L : Type} [Field L] [CharZero L] {x y gx gy : L} (hx : x ≠ 0)
    (hy : y ≠ 0) (hgx : gx = x ∨ gx = -x) (hgy : gy = y ∨ gy = -y) :
    gx * gy = x * y ↔ (gx = x ↔ gy = y) := by
  have hxy : -(x * y) ≠ x * y := neg_ne_self_of_ne_zero (mul_ne_zero hx hy)
  rcases hgx with rfl | rfl <;> rcases hgy with rfl | rfl
  · simp
  · rw [mul_neg]
    exact iff_of_false hxy fun h => neg_ne_self_of_ne_zero hy (h.mp rfl)
  · rw [neg_mul]
    exact iff_of_false hxy fun h => neg_ne_self_of_ne_zero hx (h.mpr rfl)
  · rw [neg_mul_neg]
    exact iff_of_true rfl
      (iff_of_false (neg_ne_self_of_ne_zero hx) (neg_ne_self_of_ne_zero hy))

omit [NumberField T] in
theorem sqrt_ne_zero {L : Type} [Field L] [Algebra T L] (a : Tˣ) (z : L)
    (hz : z ^ 2 = algebraMap T L a) : z ≠ 0 := by
  intro h
  rw [h, zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap T L).injective] at hz
  exact a.ne_zero hz

theorem frobenius_exists {L : Type} [Field L] [Algebra T L] [IsAlgClosure T L]
    (q : PrimeIdeal T) : ∃ φ : Gal(L/T), IsFrobenius L q (primeAbove L q) φ :=
  B0198.RamifiedCharacters.absolute_frobenius T L q _
    (B0198.RamifiedCharacters.primeAbove_spec q).1
    (B0198.RamifiedCharacters.primeAbove_spec q).2

open scoped Classical in
theorem rayCharacter_distinct {L : Type} [Field L] [Algebra T L] [IsAlgClosure T L]
    (Z₁ Z₂ : Finset (PrimeIdeal T)) (hZ₁ : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ Z₁)
    (a₁ a₂ : Tˣ) (z₁ z₂ : L) (ha₁ : ∀ p, p ∉ Z₁ → Even (ord p a₁))
    (ha₂ : ∀ p, p ∉ Z₂ → Even (ord p a₂)) (hz₁ : z₁ ^ 2 = algebraMap T L a₁)
    (hz₂ : z₂ ^ 2 = algebraMap T L a₂) (χ₁ χ₂ : RayCharacter T) (hq₂ : χ₂.Quadratic)
    (hm₁ : χ₁.modulus.val = rayModulus Z₁) (hm₂ : χ₂.modulus.val = rayModulus Z₂)
    (hv₁ : ∀ p : PrimeIdeal T, p ∉ Z₁ → χ₁.value p.asIdeal =
      if IsSquare (algebraMap T (p.adicCompletion T) a₁) then 1 else -1)
    (hv₂ : ∀ p : PrimeIdeal T, p ∉ Z₂ → χ₂.value p.asIdeal =
      if IsSquare (algebraMap T (p.adicCompletion T) a₂) then 1 else -1)
    (hns : ¬ IsSquare ((a₁ * a₂ : Tˣ) : T)) : χ₁.Distinct χ₂ := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap T L).injective
  have hS : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal ∨ ¬ Even (ord p (a₁ * a₂)) →
      p ∈ Z₁ ∪ Z₂ := by
    rintro p (h | h)
    · exact Finset.mem_union_left _ (hZ₁ p h)
    · by_contra hp
      rw [Finset.mem_union, not_or] at hp
      rw [ord_mul] at h
      exact h ((ha₁ p hp.1).add (ha₂ p hp.2))
  obtain ⟨χb, hnp, -, hbm, hbv⟩ := quadraticRayCharacter T (a₁ * a₂) hns (Z₁ ∪ Z₂) hS
  have hloc : ∀ q : PrimeIdeal T, q ∉ Z₁ ∪ Z₂ →
      χb.value q.asIdeal = χ₁.value q.asIdeal * χ₂.value q.asIdeal := by
    intro q hq
    rw [Finset.mem_union, not_or] at hq
    have hodd : (2 : 𝓞 T) ∉ q.asIdeal := fun h => hq.1 (hZ₁ q h)
    obtain ⟨φ, hφ⟩ := frobenius_exists (L := L) q
    have hP := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
    have := hP.1
    have := hP.2
    have k₁ := frobenius_fixes_sqrt_iff q hodd _ φ hφ a₁ (ha₁ q hq.1) z₁ hz₁
    have k₂ := frobenius_fixes_sqrt_iff q hodd _ φ hφ a₂ (ha₂ q hq.2) z₂ hz₂
    have hz : (z₁ * z₂) ^ 2 = algebraMap T L ((a₁ * a₂ : Tˣ) : T) := by
      rw [mul_pow, hz₁, hz₂, Units.val_mul, map_mul]
    have hev : Even (ord q (a₁ * a₂)) := by
      rw [ord_mul]
      exact (ha₁ q hq.1).add (ha₂ q hq.2)
    have kb := frobenius_fixes_sqrt_iff q hodd _ φ hφ (a₁ * a₂) hev (z₁ * z₂) hz
    have hmul := fix_mul_iff (sqrt_ne_zero a₁ z₁ hz₁) (sqrt_ne_zero a₂ z₂ hz₂)
      (galois_sqrt_sign φ a₁ z₁ hz₁) (galois_sqrt_sign φ a₂ z₂ hz₂)
    rw [← map_mul, kb, k₁, k₂] at hmul
    rw [hbv q (by rw [Finset.mem_union, not_or]; exact hq), hv₁ q hq.1, hv₂ q hq.2]
    by_cases h₁ : IsSquare (algebraMap T (q.adicCompletion T) a₁) <;>
      by_cases h₂ : IsSquare (algebraMap T (q.adicCompletion T) a₂)
    · have hb : ¬ nonsplit (a₁ * a₂) (.inl q) := fun hn => hn (hmul.mpr (iff_of_true h₁ h₂))
      rw [ite_eq_right hb, ite_eq_left h₁, ite_eq_left h₂, one_mul]
    · have hb : nonsplit (a₁ * a₂) (.inl q) :=
        show ¬ IsSquare _ from fun hs => h₂ ((hmul.mp hs).mp h₁)
      rw [ite_eq_left hb, ite_eq_left h₁, ite_eq_right h₂, one_mul]
    · have hb : nonsplit (a₁ * a₂) (.inl q) :=
        show ¬ IsSquare _ from fun hs => h₁ ((hmul.mp hs).mpr h₂)
      rw [ite_eq_left hb, ite_eq_right h₁, ite_eq_left h₂, mul_one]
    · have hb : ¬ nonsplit (a₁ * a₂) (.inl q) := fun hn => hn (hmul.mpr (iff_of_false h₁ h₂))
      rw [ite_eq_right hb, ite_eq_right h₁, ite_eq_right h₂]
      norm_num
  have hmul : ∀ I : Ideal (𝓞 T), IsCoprime I (rayModulus (Z₁ ∪ Z₂)) →
      χb.value I = χ₁.value I * χ₂.value I := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro _
      rw [map_zero, map_zero, map_zero, zero_mul]
    | h₂ x hx =>
      intro _
      rw [Ideal.isUnit_iff.mp hx, ← Ideal.one_eq_top, map_one, map_one, map_one, one_mul]
    | h₃ x p hx hp ih =>
      intro hcop
      rw [IsCoprime.mul_left_iff] at hcop
      let q : PrimeIdeal T := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
      have hq : q ∉ Z₁ ∪ Z₂ := not_mem_of_isCoprime hcop.1
      have hl : χb.value p = χ₁.value p * χ₂.value p := hloc q hq
      rw [map_mul, map_mul, map_mul, ih hcop.2, hl]
      ring
  obtain ⟨I, hIc, hI1⟩ := hnp
  rw [hbm] at hIc
  have hc₁ : IsCoprime I.val (rayModulus Z₁) :=
    hIc.of_isCoprime_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
  have hc₂ : IsCoprime I.val (rayModulus Z₂) :=
    hIc.of_isCoprime_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)
  refine ⟨I, by rw [hm₁]; exact hc₁, by rw [hm₂]; exact hc₂, fun heq => hI1 ?_⟩
  rw [hmul _ hIc, heq, ← sq]
  exact hq₂ I (by rw [hm₂]; exact hc₂)

theorem galoisRectangleDyadic : GaloisRectangleDyadic := by
  intro n c hc
  obtain ⟨K₀, hK₀, hQ⟩ := quadraticRectangle n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro T L _ _ _ _ _ hn A B C₀ hA hB hC₀ r ψ Z hcont hdy hunr hmod hdist s P φ hP hsZ hsB hr
    hs u v hu hv
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap T L).injective
  choose a z ha hz hzψ using fun i => exists_kummer (Z i) (hdy i) (ψ i) (hcont i) (hunr i)
  choose χ hχq hχm hχv using fun i => exists_rayCharacter (a i) (Z i) (hdy i) (ha i)
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hval : ∀ i, ∀ p ∈ s, (((ψ i (φ p) : ℤˣ) : ℤ) : ℂ) = (χ i).value p.asIdeal := by
    intro i p hp
    obtain ⟨hPp, hPl, hF⟩ := hP p hp
    have hpZ := hsZ p hp i
    have hodd : (2 : 𝓞 T) ∉ p.asIdeal := fun h => hpZ (hdy i p h)
    have key := frobenius_fixes_sqrt_iff p hodd (P p) (φ p) hF (a i) (ha i p hpZ) (z i) (hz i)
    rw [hχv i p hpZ]
    rcases Int.units_eq_one_or (ψ i (φ p)) with h1 | h1
    · rw [ite_eq_left (key.mp ((hzψ i (φ p)).mpr h1)), h1]
      simp
    · have hn1 : ψ i (φ p) ≠ 1 := by rw [h1]; exact hne
      rw [ite_eq_right (fun h => hn1 ((hzψ i (φ p)).mp (key.mpr h))), h1]
      simp
  have hdistχ : ∀ i j, i ≠ j → (χ i).Distinct (χ j) := by
    intro i j hij
    obtain ⟨g, hg⟩ := hdist i j hij
    refine rayCharacter_distinct (Z i) (Z j) (hdy i) (a i) (a j) (z i) (z j) (ha i) (ha j)
      (hz i) (hz j) (χ i) (χ j) (hχq j) (hχm i) (hχm j) (hχv i) (hχv j) ?_
    rintro ⟨t, ht⟩
    apply hg
    have hzz : (z i * z j) ^ 2 = algebraMap T L t ^ 2 := by
      rw [mul_pow, hz i, hz j, ← map_mul, ← Units.val_mul, ht, ← map_pow, sq]
    have hfix : g (z i) * g (z j) = z i * z j := by
      rw [← map_mul]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzz with h | h <;> rw [h] <;> simp
    have hiff := (fix_mul_iff (sqrt_ne_zero _ _ (hz i)) (sqrt_ne_zero _ _ (hz j))
      (galois_sqrt_sign g (a i) (z i) (hz i)) (galois_sqrt_sign g (a j) (z j) (hz j))).mp hfix
    rw [hzψ i g, hzψ j g] at hiff
    rcases Int.units_eq_one_or (ψ i g) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ψ j g) with h2 | h2
    · rw [h1, h2]
    · exact absurd (hiff.mp h1) (by rw [h2]; exact hne)
    · exact absurd (hiff.mpr h2) (by rw [h1]; exact hne)
    · rw [h1, h2]
  let ι : PrimeIdeal T → IntegralIdeal T := fun p =>
    ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩
  have hι : Function.Injective ι := fun p q h =>
    HeightOneSpectrum.ext (congrArg Subtype.val h)
  let v' : IntegralIdeal T → ℂ := fun I => if h : ∃ p ∈ s, ι p = I then v h.choose else 0
  have hv' : ∀ p ∈ s, v' (ι p) = v p := by
    intro p hp
    have h : ∃ q ∈ s, ι q = ι p := ⟨p, hp, rfl⟩
    have e : v' (ι p) = v h.choose := dite_eq_left h
    rw [e, hι h.choose_spec.2]
  have hsum : ∑ i, ∑ I ∈ s.image ι, u i * v' I * (χ i).value I.val =
      ∑ i, ∑ p ∈ s, u i * v p * (((ψ i (φ p) : ℤˣ) : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image fun p _ q _ h => hι h]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hv' p hp, hval i p hp]
  rw [← hsum]
  refine hQ T hn A B C₀ (by linarith) (by linarith) (by linarith) r (s.image ι) χ u v' hr ?_ ?_
    ?_ hdistχ hu ?_
  · rw [Finset.card_image_of_injective _ hι]
    exact hs
  · intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact hsB p hp
  · intro i
    refine ⟨hχq i, ?_⟩
    change (Ideal.absNorm (χ i).modulus.val : ℝ) ≤ A ^ C₀
    rw [hχm i]
    exact hmod i
  · intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    rw [hv' p hp]
    exact hv p hp

end B0198.Moment.Arith
