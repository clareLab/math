module

public import B0198.Arithmetic.RayCount
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace B0198.Arithmetic

open NumberField
open scoped Classical nonZeroDivisors

noncomputable def rationalIdeal (n : ℕ) (hn : n ≠ 0) : IntegralIdeal ℚ :=
  ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn))⟩

theorem absNorm_rationalIdeal (n : ℕ) (hn : n ≠ 0) :
    Ideal.absNorm (rationalIdeal n hn).val = n := by
  simp only [rationalIdeal, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    Module.finrank_self, pow_one]

theorem rationalIdeal_absNorm (I : IntegralIdeal ℚ) :
    I.val = Ideal.span {(Ideal.absNorm I.val : 𝓞 ℚ)} := by
  let n := Ideal.absNorm I.val
  have hn := (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  obtain ⟨J, he⟩ := Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem I.val)
  have hh : n = n * Ideal.absNorm J := by
    have h := absNorm_rationalIdeal n hn
    change Ideal.absNorm (Ideal.span {(Ideal.absNorm I.val : 𝓞 ℚ)}) = n at h
    rw [he, map_mul] at h
    exact h.symm
  have hj : Ideal.absNorm J = 1 := mul_left_cancel₀ hn (hh.symm.trans (mul_one n).symm)
  rw [he, Ideal.absNorm_eq_one_iff.mp hj, Ideal.mul_top]

theorem rationalIdeal_coprime (I : IntegralIdeal ℚ) (m : ℕ) (hm : m ≠ 0) :
    IsCoprime I.val (rationalIdeal m hm).val ↔ Nat.Coprime (Ideal.absNorm I.val) m := by
  conv_lhs => rw [rationalIdeal_absNorm I]
  rw [rationalIdeal, Ideal.isCoprime_span_singleton_iff, ← Nat.isCoprime_iff_coprime]
  constructor
  · intro h
    simpa using h.map Rat.ringOfIntegersEquiv.toRingHom
  · intro h
    simpa using h.map Rat.ringOfIntegersEquiv.symm.toRingHom

theorem rationalIdeal_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    rationalIdeal (m * n) (mul_ne_zero hm hn) = rationalIdeal m hm * rationalIdeal n hn := by
  apply Subtype.ext
  simp only [rationalIdeal, Nat.cast_mul, Submonoid.coe_mul,
    Ideal.span_singleton_mul_span_singleton]

theorem rationalInteger_pos {x : 𝓞 ℚ} (h : ∀ σ : ℚ →+* ℝ, 0 < σ x.val) :
    ∃ n : ℕ, 0 < n ∧ x = (n : 𝓞 ℚ) := by
  let z := Rat.ringOfIntegersEquiv x
  have he : (z : ℚ) = x.val := Rat.ringOfIntegersEquiv_apply_coe x
  have hp := h (algebraMap ℚ ℝ)
  rw [← he, map_intCast] at hp
  have hz : 0 < z := by exact_mod_cast hp
  refine ⟨z.toNat, by omega, Rat.ringOfIntegersEquiv.injective ?_⟩
  rw [map_natCast, Int.toNat_of_nonneg hz.le]

end B0198.Arithmetic
