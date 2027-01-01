module

public import B0199.Moment.Arith.LocalRoots
public import B0198.Arithmetic.PrincipalRay
public import B0198.Arithmetic.PrincipalDivisors

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Finset
open scoped Classical nonZeroDivisors

section Values

variable (p : ℕ) [Fact p.Prime]

theorem exp_two_pi_mod (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m % p : ℕ) : ℂ) / p) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : 2 * Real.pi * Complex.I * (m : ℂ) / p =
      2 * Real.pi * Complex.I * ((m % p : ℕ) : ℂ) / p + ((m / p : ℕ) : ℂ) *
        (2 * Real.pi * Complex.I) := by
    have h := Nat.div_add_mod m p
    have h' : (m : ℂ) = (p : ℂ) * ((m / p : ℕ) : ℂ) + ((m % p : ℕ) : ℂ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h]
    rw [h']
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem charValue_mul (a b : Multiplicative (ZMod p)) :
    charValue p (a * b) = charValue p a * charValue p b := by
  unfold charValue
  rw [toAdd_mul, ZMod.val_add, exp_two_pi_mod, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem charValue_one : charValue p 1 = 1 := by
  simp [charValue]

omit [Fact p.Prime] in
theorem norm_charValue (a : Multiplicative (ZMod p)) : ‖charValue p a‖ = 1 := by
  unfold charValue
  have e : 2 * Real.pi * Complex.I * ((Multiplicative.toAdd a).val : ℂ) / p =
      ((2 * Real.pi * (Multiplicative.toAdd a).val / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem charValue_injective : Function.Injective (charValue p) := by
  intro a b h
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold charValue at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e : ((Multiplicative.toAdd a).val : ℂ) = (Multiplicative.toAdd b).val + n * p := by
    have h2 := congrArg (fun z => z * p / (2 * Real.pi * Complex.I)) hn
    field_simp at h2
    linear_combination h2
  have e' : ((Multiplicative.toAdd a).val : ℤ) = (Multiplicative.toAdd b).val + n * p := by
    exact_mod_cast e
  have ha := ZMod.val_lt (Multiplicative.toAdd a)
  have hb := ZMod.val_lt (Multiplicative.toAdd b)
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have : n * (p : ℤ) ≤ -p := by nlinarith
      omega
    · have : (p : ℤ) ≤ n * p := by nlinarith
      omega
  rw [hn0, zero_mul, add_zero] at e'
  have hv : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by exact_mod_cast e'
  exact ZMod.val_injective p hv

end Values

variable {p : ℕ} [Fact p.Prime] {T : Type} [Field T] [NumberField T]

variable (p) in
def powerMultiplicity (Z : Finset (PrimeIdeal T)) (f : PrimeIdeal T → ZMod p)
    (I : IntegralIdeal T) (w : PrimeIdeal T) : ZMod p :=
  if w ∉ Z then (multiplicity w.asIdeal I.val : ZMod p) * f w else 0

variable (p) in
def powerSum (Z : Finset (PrimeIdeal T)) (f : PrimeIdeal T → ZMod p) (I : IntegralIdeal T) :
    ZMod p :=
  ∑ᶠ w, powerMultiplicity p Z f I w

theorem powerMultiplicity_finite (Z : Finset (PrimeIdeal T)) (f : PrimeIdeal T → ZMod p)
    (I : IntegralIdeal T) : (Function.support (powerMultiplicity p Z f I)).Finite := by
  refine (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).subset ?_
  intro w hw
  by_contra hn
  exact hw (by simp [powerMultiplicity, multiplicity_eq_zero_of_not_dvd hn])

theorem powerSum_mul (Z : Finset (PrimeIdeal T)) (f : PrimeIdeal T → ZMod p)
    (I J : IntegralIdeal T) : powerSum p Z f (I * J) = powerSum p Z f I + powerSum p Z f J := by
  unfold powerSum
  rw [← finsum_add_distrib (powerMultiplicity_finite Z f I) (powerMultiplicity_finite Z f J)]
  congr 1
  funext w
  simp only [powerMultiplicity, Submonoid.coe_mul, multiplicity_mul w.prime
    (FiniteMultiplicity.of_prime_left w.prime (nonZeroDivisors.coe_ne_zero (I * J))),
    Nat.cast_add]
  split <;> ring

variable (p) in
def rayValue (m : IntegralIdeal T) (g : IntegralIdeal T → ZMod p)
    (hg : ∀ I J, g (I * J) = g I + g J) : Ideal (𝓞 T) →*₀ ℂ where
  toFun I := if h : I ≠ 0 then
    if IsCoprime I m.val then charValue p (Multiplicative.ofAdd
      (g ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩)) else 0
    else 0
  map_zero' := by simp
  map_one' := by
    have h1 : g 1 = 0 := by simpa using hg 1 1
    rw [dite_eq_left one_ne_zero, ite_eq_left isCoprime_one_left]
    change charValue p (Multiplicative.ofAdd (g 1)) = _
    rw [h1]
    exact charValue_one p
  map_mul' := by
    intro I J
    by_cases hi : I = 0
    · simp [hi]
    by_cases hj : J = 0
    · simp [hj]
    rw [dite_eq_left (mul_ne_zero hi hj), dite_eq_left hi, dite_eq_left hj]
    let A : IntegralIdeal T := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
    let B : IntegralIdeal T := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
    have he : IsCoprime (I * J) m.val ↔ IsCoprime I m.val ∧ IsCoprime J m.val :=
      ⟨fun h => ⟨h.of_mul_left_left, h.of_mul_left_right⟩, fun h => h.1.mul_left h.2⟩
    rw [he]
    by_cases hI : IsCoprime I m.val
    · by_cases hJ : IsCoprime J m.val
      · rw [ite_eq_left ⟨hI, hJ⟩, ite_eq_left hI, ite_eq_left hJ]
        change charValue p (Multiplicative.ofAdd (g (A * B))) =
          charValue p (Multiplicative.ofAdd (g A)) * charValue p (Multiplicative.ofAdd (g B))
        rw [hg, ofAdd_add, charValue_mul]
      · simp [hJ]
    · simp [hI]

theorem rayValue_apply (m : IntegralIdeal T) (g : IntegralIdeal T → ZMod p)
    (hg : ∀ I J, g (I * J) = g I + g J) (I : IntegralIdeal T) :
    rayValue p m g hg I.val =
      if IsCoprime I.val m.val then charValue p (Multiplicative.ofAdd (g I)) else 0 := by
  simp only [rayValue, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    dite_eq_left (nonZeroDivisors.coe_ne_zero I)]

variable (p) in
def powerRayCharacter (m : IntegralIdeal T) (g : IntegralIdeal T → ZMod p)
    (hg : ∀ I J, g (I * J) = g I + g J)
    (hp : ∀ (x : 𝓞 T) (hx : x ≠ 0), x - 1 ∈ m.val → g (principalIdeal x hx) = 0) :
    RayCharacter T where
  modulus := m
  value := rayValue p m g hg
  norm_eq I h := by
    rw [rayValue_apply, ite_eq_left h]
    exact norm_charValue p _
  vanishes I h := by rw [rayValue_apply, ite_eq_right h]
  principal x hx hm _ := by
    have hc : IsCoprime (principalIdeal x hx).val m.val := Ideal.isCoprime_iff_exists.mpr
      ⟨x, Ideal.subset_span (by simp), -(x - 1), m.val.neg_mem hm, by ring⟩
    change rayValue p m g hg (principalIdeal x hx).val = _
    rw [rayValue_apply, ite_eq_left hc, hp x hx hm, ofAdd_zero]
    exact charValue_one p

theorem rayModulusP_ne_zero (Z : Finset (PrimeIdeal T)) : rayModulusP p Z ≠ 0 := by
  unfold rayModulusP
  rw [Finset.prod_ne_zero_iff]
  intro w _
  exact pow_ne_zero _ w.ne_bot

variable (p) in
def rayIdealP (Z : Finset (PrimeIdeal T)) : IntegralIdeal T :=
  ⟨rayModulusP p Z, mem_nonZeroDivisors_of_ne_zero (rayModulusP_ne_zero Z)⟩

theorem isCoprime_rayModulusP {w : PrimeIdeal T} {Z : Finset (PrimeIdeal T)} (hw : w ∉ Z) :
    IsCoprime w.asIdeal (rayModulusP p Z) := by
  unfold rayModulusP
  refine IsCoprime.prod_right fun q hq => IsCoprime.pow_right ?_
  have hne : w.asIdeal ≠ q.asIdeal := fun h =>
    hw (by rw [IsDedekindDomain.HeightOneSpectrum.ext h]; exact hq)
  exact Ideal.isCoprime_iff_sup_eq.mpr (w.isMaximal.coprime_of_ne q.isMaximal hne)

theorem rayModulusP_le {w : PrimeIdeal T} {Z : Finset (PrimeIdeal T)} (hw : w ∈ Z) :
    rayModulusP p Z ≤ w.asIdeal ^ (p * (ord w (Units.mk0 (p : T)
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).toNat / (p - 1) + 1) := by
  unfold rayModulusP
  exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hw)

def primeIntegral (w : PrimeIdeal T) : IntegralIdeal T :=
  ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩

theorem primeIntegral_injective : Function.Injective (primeIntegral (T := T)) := by
  intro v w h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)

theorem powerSum_prime (Z : Finset (PrimeIdeal T)) (f : PrimeIdeal T → ZMod p)
    (w : PrimeIdeal T) (hw : w ∉ Z) : powerSum p Z f (primeIntegral w) = f w := by
  rw [powerSum, finsum_eq_single _ w]
  · simp [powerMultiplicity, hw, primeIntegral, prime_multiplicity]
  · intro v hv
    simp [powerMultiplicity, primeIntegral, prime_multiplicity, hv]

variable {L : Type} [Field L] [Algebra T L] [IsAlgClosure T L]

theorem exists_powerRayCharacter (hp2 : p ≠ 2) (hin : CoreInputs p) {ζ : T}
    (hζ : IsPrimitiveRoot ζ p) (ψ : Gal(L/T) →* Multiplicative (ZMod p))
    (hψc : IsLocallyConstant ψ) (Z : Finset (PrimeIdeal T))
    (hZ : ∀ w : PrimeIdeal T, (p : 𝓞 T) ∈ w.asIdeal → w ∈ Z)
    (hψ : ∀ w, w ∉ Z → ∀ g ∈ (primeAbove L w).inertia Gal(L/T), ψ g = 1)
    (φ : PrimeIdeal T → Gal(L/T)) (hφ : ∀ w, IsFrobenius L w (primeAbove L w) (φ w)) :
    ∃ χ : RayCharacter T, χ.modulus.val = rayModulusP p Z ∧
      ∀ w, w ∉ Z → χ.value w.asIdeal = charValue p (ψ (φ w)) := by
  let f : PrimeIdeal T → ZMod p := fun w => Multiplicative.toAdd (ψ (φ w))
  have hprin : ∀ (x : 𝓞 T) (hx : x ≠ 0), x - 1 ∈ (rayIdealP p Z).val →
      powerSum p Z f (principalIdeal x hx) = 0 := by
    intro x hx hm
    have hx' : algebraMap (𝓞 T) T x ≠ 0 := by simpa using hx
    let xu : Tˣ := Units.mk0 _ hx'
    have hord : ∀ w, ord w xu = (multiplicity w.asIdeal (Ideal.span {x}) : ℤ) := fun w =>
      ord_integral w x hx
    have hxw : ∀ w ∈ Z, x ∉ w.asIdeal := by
      intro w hw h
      have h1 : x - 1 ∈ w.asIdeal :=
        Ideal.pow_le_self (Nat.succ_ne_zero _) (rayModulusP_le hw hm)
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.sub_mem _ h h1))
    have hxZ : ∀ w ∈ Z, ord w xu = 0 := by
      intro w hw
      rw [hord, Nat.cast_eq_zero]
      exact multiplicity_eq_zero_of_not_dvd fun hd =>
        hxw w hw (Ideal.dvd_span_singleton.mp hd)
    have hxint : ∀ w, 0 ≤ ord w xu := fun w => by rw [hord]; exact Nat.cast_nonneg _
    have hloc : ∀ w ∈ Z, ∃ r : L, r ^ p = algebraMap T L xu ∧ r ≠ 0 ∧
        ∀ g ∈ decomposition L (.inl w), g r = r := fun w hw =>
      exists_fixed_root hp2 hζ w x (rayModulusP_le hw hm)
    have key := sum_ord_frobenius_eq_zero hp2 hin hζ ψ hψc Z hZ hψ φ hφ xu hxint hxZ hloc
    have hsupp : Function.support (powerMultiplicity p Z f (principalIdeal x hx)) ⊆
        ↑(ord_support_finite xu).toFinset := by
      intro w hw
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h0
      apply hw
      by_cases hwZ : w ∈ Z
      · simp [powerMultiplicity, hwZ]
      · have hm0 : multiplicity w.asIdeal (Ideal.span {x}) = 0 := by
          have := hord w
          rw [h0] at this
          exact_mod_cast this.symm
        simp only [powerMultiplicity, hwZ, not_false_eq_true, ↓reduceIte]
        change ((multiplicity w.asIdeal (Ideal.span {x}) : ℕ) : ZMod p) * f w = 0
        rw [hm0, Nat.cast_zero, zero_mul]
    rw [powerSum, finsum_eq_sum_of_support_subset _ hsupp]
    rw [← key]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwZ : w ∉ Z := fun h => (Set.Finite.mem_toFinset _).mp hw (hxZ w h)
    simp only [powerMultiplicity, hwZ, not_false_eq_true, ↓reduceIte]
    change ((multiplicity w.asIdeal (Ideal.span {x}) : ℕ) : ZMod p) * f w = _
    rw [hord, Int.cast_natCast]
  refine ⟨powerRayCharacter p (rayIdealP p Z) (powerSum p Z f) (powerSum_mul Z f) hprin, rfl,
    fun w hw => ?_⟩
  change rayValue p (rayIdealP p Z) (powerSum p Z f) (powerSum_mul Z f)
    (primeIntegral w).val = _
  rw [rayValue_apply]
  simp only [show IsCoprime (primeIntegral w).val (rayIdealP p Z).val from
    isCoprime_rayModulusP hw, ↓reduceIte]
  rw [powerSum_prime Z f w hw]
  rfl

end B0199.Moment.Arith
