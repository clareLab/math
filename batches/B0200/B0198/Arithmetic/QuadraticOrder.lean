module

public import B0198.Arithmetic.Valuations

@[expose] public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

def orderExponents (a : SquareClass (p.adicCompletion K)) : Set ℕ :=
  {d | ∃ t u : p.adicCompletionIntegers K, ∃ z : (p.adicCompletion K)ˣ,
    z.val = t.val ^ 2 - 4 * u.val ∧ QuotientGroup.mk z = a ∧
      adicCompletion.valuation K p z.val = exp (-(d : ℤ))}

noncomputable def localOrd (z : (p.adicCompletion K)ˣ) : ℤ :=
  -log (adicCompletion.valuation K p z.val)

theorem localOrd_mul (x y : (p.adicCompletion K)ˣ) :
    localOrd p (x * y) = localOrd p x + localOrd p y := by
  let v := adicCompletion.valuation K p
  have hx : v x.val ≠ 0 := (map_ne_zero v).mpr x.ne_zero
  have hy : v y.val ≠ 0 := (map_ne_zero v).mpr y.ne_zero
  unfold localOrd
  rw [Units.val_mul, map_mul, log_mul hx hy, neg_add]

noncomputable def localUnit (a : Kˣ) : (p.adicCompletion K)ˣ :=
  Units.map (algebraMap K (p.adicCompletion K) : K →* p.adicCompletion K) a

theorem localUnit_valuation (a : Kˣ) :
    adicCompletion.valuation K p (localUnit p a).val = exp (-ord p a) := by
  exact (valuedAdicCompletion_eq_valuation' p a.val).trans (ord_valuation p a)

theorem localOrd_localUnit (a : Kˣ) : localOrd p (localUnit p a) = ord p a := by
  rw [localOrd, localUnit_valuation, log_exp, neg_neg]

theorem localOrd_exp (x : (p.adicCompletion K)ˣ) :
    adicCompletion.valuation K p x.val = exp (-localOrd p x) := by
  rw [localOrd, neg_neg, exp_log ((map_ne_zero _).mpr x.ne_zero)]

theorem localOrd_nonneg_iff (x : (p.adicCompletion K)ˣ) :
    0 ≤ localOrd p x ↔ x.val ∈ p.adicCompletionIntegers K := by
  change _ ↔ adicCompletion.valuation K p x.val ≤ 1
  rw [localOrd_exp]
  simp

theorem localOrd_two :
    0 ≤ ord p (Units.mk0 2 (by simp)) := by
  have he := p.valuation_le_one (K := K) (2 : 𝓞 K)
  change p.valuation K (algebraMap (𝓞 K) K 2) ≤ 1 at he
  rw [map_ofNat] at he
  have hx := ord_valuation p (Units.mk0 2 (by simp))
  rw [Units.val_mk0] at hx
  rw [hx] at he
  simpa using he

theorem exists_localOrd (m : ℤ) : ∃ z : (p.adicCompletion K)ˣ, localOrd p z = m := by
  obtain ⟨x, hx⟩ := p.valuation_surjective (K := K) (exp (-m))
  have h : x ≠ 0 := by
    intro he
    rw [he, map_zero] at hx
    exact exp_ne_zero hx.symm
  let y := Units.mk0 x h
  have hy := ord_valuation p y
  change p.valuation K x = _ at hy
  rw [hx, exp_inj, neg_inj] at hy
  exact ⟨localUnit p y, (localOrd_localUnit p y).trans hy.symm⟩

theorem orderExponent_mem (x : (p.adicCompletion K)ˣ) :
    2 * (ord p (Units.mk0 2 (by simp))).toNat + (localOrd p x % 2).toNat ∈
      orderExponents p (QuotientGroup.mk x) := by
  let t := localUnit p (Units.mk0 2 (by simp))
  obtain ⟨z, hz⟩ := exists_localOrd p (-(localOrd p x / 2))
  let y := x * z ^ 2
  have hy : localOrd p y = localOrd p x % 2 := by
    rw [show y = x * z ^ 2 from rfl, sq, localOrd_mul, localOrd_mul, hz]
    omega
  have hi : y.val ∈ p.adicCompletionIntegers K :=
    (localOrd_nonneg_iff p y).mp (by rw [hy]; omega)
  refine ⟨0, -⟨y.val, hi⟩, y * t ^ 2, ?_, ?_, ?_⟩
  · have ht : t.val = 2 := by
      change algebraMap K (p.adicCompletion K) 2 = 2
      rw [map_ofNat]
    change (y * t ^ 2).val = (0 : p.adicCompletion K) ^ 2 - 4 * -y.val
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ht]
    ring
  · symm
    refine (squareClass_eq _ _).mpr ⟨z * t, ?_⟩
    rw [mul_pow, ← mul_assoc]
  · rw [localOrd_exp, sq, localOrd_mul, localOrd_mul p t t, hy]
    have ht : localOrd p t = ord p (Units.mk0 2 (by simp)) := localOrd_localUnit p _
    rw [ht]
    have := localOrd_two p
    congr 1
    omega

theorem orderExponent_parity (x : (p.adicCompletion K)ˣ) {d : ℕ}
    (hd : d ∈ orderExponents p (QuotientGroup.mk x)) :
    (d : ℤ) % 2 = localOrd p x % 2 := by
  obtain ⟨_, _, y, _, he, hv⟩ := hd
  obtain ⟨z, hz⟩ := (squareClass_eq _ _).mp he.symm
  have hy : localOrd p y = d := by rw [localOrd, hv, log_exp, neg_neg]
  rw [hz, sq, localOrd_mul, localOrd_mul] at hy
  omega

end B0198.Arithmetic
